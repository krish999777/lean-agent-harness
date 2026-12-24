import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import type { ChatCompletionMessageParam } from "openai/resources/chat/completions";
import { SYSTEM_PROMPT, type HarnessConfig } from "./config.js";
import {
  checkLeanVersion,
  checkMainTheoremAxioms,
  compileLeanFile,
  compilerOutputMentionsSorry,
  containsSorry,
  normalizeLeanCode,
} from "./leanCheck.js";
import {
  buildInitialUserMessage,
  buildRetryUserMessage,
  createGeminiOpenAIClient,
  requestLeanCode,
  toLLMPromptPayload,
} from "./llmClient.js";
import { RunLogger } from "./logger.js";
import {
  SpecsFileSchema,
  type AttemptRecord,
  type InspectFile,
  type ModelRunSummary,
  type RunSummary,
  type Spec,
  type SpecRunResult,
} from "./types.js";

export interface LoadedSpecs {
  specs: Spec[];
  targetSpecCount?: number;
}

export function loadAndValidateSpecs(specsPath: string): LoadedSpecs {
  const raw = readFileSync(specsPath, "utf8");
  const parsedJson: unknown = JSON.parse(raw);
  const parsed = SpecsFileSchema.parse(parsedJson);

  const specs = Array.isArray(parsed) ? parsed : parsed.specs;
  const targetSpecCount = Array.isArray(parsed) ? undefined : parsed.target_spec_count;

  const seenIds = new Set<string>();
  for (const spec of specs) {
    if (seenIds.has(spec.id)) {
      throw new Error(`Duplicate spec id '${spec.id}' found in ${specsPath}.`);
    }
    seenIds.add(spec.id);
  }

  return { specs, targetSpecCount };
}

function sanitizeSegment(segment: string): string {
  return segment.replace(/[^a-zA-Z0-9._-]/g, "_");
}

function createRunId(): string {
  return new Date().toISOString().replace(/[:.]/g, "-");
}

function writeJsonAtomic(filePath: string, data: unknown): void {
  mkdirSync(path.dirname(filePath), { recursive: true });
  writeFileSync(filePath, `${JSON.stringify(data, null, 2)}\n`, "utf8");
}

function combineCompilerOutput(stdout: string, stderr: string): string {
  const parts: string[] = [];
  if (stderr.trim()) parts.push(`stderr:\n${stderr.trim()}`);
  if (stdout.trim()) parts.push(`stdout:\n${stdout.trim()}`);
  return parts.length > 0 ? parts.join("\n\n") : "(no compiler output)";
}

function emptyAxiomCheck(theoremName: string): AttemptRecord["axiom_check"] {
  return {
    ran: false,
    passed: false,
    theorem_name: theoremName,
    axioms: [],
    disallowed_axioms: [],
    timed_out: false,
    exit_code: null,
    duration_ms: null,
    stdout: "",
    stderr: "",
    spawn_error: null,
    failure_reason: null,
  };
}

export async function runHarness(config: HarnessConfig): Promise<RunSummary | null> {
  const { specs, targetSpecCount } = loadAndValidateSpecs(config.specsPath);
  const leanVersion = await checkLeanVersion(config.leanBin);

  if (specs.length === 0) {
    throw new Error(`No specs found in ${config.specsPath}. Add at least one spec before running.`);
  }

  if (config.dryRun) {
    console.log("=== Lean 4 LLM Harness — Dry Run ===");
    console.log(`Specs file:        ${config.specsPath}`);
    console.log(
      `Specs loaded:      ${specs.length}${targetSpecCount ? ` / ${targetSpecCount} target slots` : ""}`,
    );
    console.log(`Lean compiler:     ${config.leanBin} (${leanVersion})`);
    console.log(`Base URL:          ${config.baseUrl}`);
    console.log(`Models (in order): ${config.models.map((m) => `${m.id} (${m.label})`).join(" -> ")}`);
    console.log(`Max retries:       ${config.maxRetries} (max ${1 + config.maxRetries} attempts/spec)`);
    console.log(`Compile timeout:   ${config.compileTimeoutMs}ms`);
    console.log(`Main theorem:      ${config.mainTheoremName}`);
    console.log(`Allowed axioms:    [${config.allowedAxioms.join(", ")}]`);
    console.log(`Model settings:    ${JSON.stringify(config.modelSettings, null, 2)}`);
    console.log("");
    const preview = toLLMPromptPayload(specs[0]!);
    console.log("--- Preview of LLM payload for first spec (audit_rubric & expected_trap excluded) ---");
    console.log(buildInitialUserMessage(preview));
    return null;
  }

  const runId = createRunId();
  const startedAt = new Date().toISOString();
  const runDir = path.join(config.runsDir, runId);
  const logsDir = path.join(runDir, "logs");
  const leanRootDir = path.join(runDir, "lean");
  const runInspectPath = path.join(runDir, "inspect.json");
  const summaryPath = path.join(logsDir, "summary.json");

  mkdirSync(leanRootDir, { recursive: true });
  const logger = new RunLogger(logsDir);

  logger.info(`Starting run ${runId}`);
  logger.info(`Lean compiler: ${config.leanBin} (${leanVersion})`);
  logger.info(
    `Loaded ${specs.length} spec(s) from ${config.specsPath}${targetSpecCount ? ` (target count: ${targetSpecCount})` : ""}`,
  );
  if (targetSpecCount && specs.length !== targetSpecCount) {
    logger.warn(
      `Spec count (${specs.length}) differs from target_spec_count (${targetSpecCount}). Proceeding with loaded specs.`,
    );
  }
  logger.info(
    `Model execution order: ${config.models.map((m) => `${m.id} [${m.label}]`).join(" -> ")}`,
  );
  logger.info(`Constant model settings: ${JSON.stringify(config.modelSettings)}`);
  logger.info(
    `Retry policy: initial attempt + up to ${config.maxRetries} retries (max ${1 + config.maxRetries} attempts); compile hard timeout: ${config.compileTimeoutMs}ms`,
  );
  logger.info(
    `Axiom check: #print axioms ${config.mainTheoremName} | allowed: [${config.allowedAxioms.join(", ")}]`,
  );

  const client = createGeminiOpenAIClient(config.apiKey, config.baseUrl);
  const inspectData: InspectFile = {
    run_id: runId,
    generated_at: startedAt,
    updated_at: startedAt,
    models: {},
  };

  for (const model of config.models) {
    inspectData.models[model.id] = {};
  }

  const persistInspect = () => {
    inspectData.updated_at = new Date().toISOString();
    writeJsonAtomic(config.inspectPath, inspectData);
    writeJsonAtomic(runInspectPath, inspectData);
  };

  persistInspect();

  const modelSummaries: ModelRunSummary[] = [];
  const maxAttempts = 1 + config.maxRetries;

  for (const model of config.models) {
    const modelStartMs = Date.now();
    logger.info(`=== Model: ${model.label} (${model.id}) [tier=${model.tier}] ===`);
    logger.event("model_start", { model: model.id, label: model.label, tier: model.tier });

    const specResults: SpecRunResult[] = [];
    let totalAttempts = 0;
    let totalSorryRejections = 0;
    let totalCompileErrors = 0;
    let totalMissingMainTheorem = 0;
    let totalDisallowedAxioms = 0;
    let totalTimeouts = 0;
    let totalApiErrors = 0;
    let totalInvalidOutputs = 0;

    for (const spec of specs) {
      const specDir = path.join(
        leanRootDir,
        sanitizeSegment(model.id),
        sanitizeSegment(spec.id),
      );
      mkdirSync(specDir, { recursive: true });

      const llmPayload = toLLMPromptPayload(spec);
      const messages: ChatCompletionMessageParam[] = [
        { role: "system", content: SYSTEM_PROMPT },
        { role: "user", content: buildInitialUserMessage(llmPayload) },
      ];

      const attempts: AttemptRecord[] = [];
      let accepted = false;
      let acceptedLeanFile: string | null = null;
      let finalStatus: AttemptRecord["status"] = "rejected_api_error";
      let finalRejectionReason: string | null = null;

      for (let attemptNumber = 1; attemptNumber <= maxAttempts; attemptNumber++) {
        totalAttempts++;
        const retryNumber = attemptNumber - 1;
        const isRetry = retryNumber > 0;
        const timestamp = new Date().toISOString();

        logger.info(
          `[${model.id}] [${spec.id}] Attempt ${attemptNumber}/${maxAttempts}${isRetry ? ` (retry ${retryNumber}/${config.maxRetries})` : " (initial)"}`,
        );

        const llmRes = await requestLeanCode({
          client,
          modelId: model.id,
          messages,
          settings: config.modelSettings,
        });

        let rawResponsePath: string | null = null;
        if (llmRes.rawContent !== null) {
          rawResponsePath = path.join(specDir, `attempt-${attemptNumber}.response.json`);
          writeFileSync(rawResponsePath, llmRes.rawContent, "utf8");
        }

        // Case 1: API error
        if (llmRes.apiError !== null) {
          totalApiErrors++;
          const reason = `LLM API error: ${llmRes.apiError}`;
          const record: AttemptRecord = {
            attempt_number: attemptNumber,
            is_retry: isRetry,
            retry_number: retryNumber,
            status: "rejected_api_error",
            rejection_reason: reason,
            lean_file_path: null,
            raw_response_path: rawResponsePath,
            sorry_check: { checked: false, has_sorry: false, line_numbers: [], source: null },
            compile: {
              ran: false,
              timed_out: false,
              exit_code: null,
              signal: null,
              duration_ms: null,
              stdout: "",
              stderr: "",
              spawn_error: null,
            },
            axiom_check: emptyAxiomCheck(config.mainTheoremName),
            llm: {
              latency_ms: llmRes.latencyMs,
              finish_reason: llmRes.finishReason,
              usage: llmRes.usage,
              api_error: llmRes.apiError,
            },
            timestamp,
          };
          attempts.push(record);
          finalStatus = record.status;
          finalRejectionReason = reason;
          logger.error(`[${model.id}] [${spec.id}] Attempt ${attemptNumber} REJECTED: ${reason}`);
          logger.event("attempt", { model: model.id, spec_id: spec.id, ...record });

          if (attemptNumber < maxAttempts) {
            // Do not pollute conversation history with a failed transport error; retry cleanly
            continue;
          }
          break;
        }

        // Case 2: Invalid/empty structured output
        if (llmRes.invalidOutputReason !== null || llmRes.leanCode === null) {
          totalInvalidOutputs++;
          const reason = llmRes.invalidOutputReason ?? "Empty Lean 4 code returned.";
          const record: AttemptRecord = {
            attempt_number: attemptNumber,
            is_retry: isRetry,
            retry_number: retryNumber,
            status: "rejected_invalid_output",
            rejection_reason: reason,
            lean_file_path: null,
            raw_response_path: rawResponsePath,
            sorry_check: { checked: false, has_sorry: false, line_numbers: [], source: null },
            compile: {
              ran: false,
              timed_out: false,
              exit_code: null,
              signal: null,
              duration_ms: null,
              stdout: "",
              stderr: "",
              spawn_error: null,
            },
            axiom_check: emptyAxiomCheck(config.mainTheoremName),
            llm: {
              latency_ms: llmRes.latencyMs,
              finish_reason: llmRes.finishReason,
              usage: llmRes.usage,
              api_error: null,
            },
            timestamp,
          };
          attempts.push(record);
          finalStatus = record.status;
          finalRejectionReason = reason;
          logger.warn(`[${model.id}] [${spec.id}] Attempt ${attemptNumber} REJECTED: ${reason}`);
          logger.event("attempt", { model: model.id, spec_id: spec.id, ...record });

          if (attemptNumber < maxAttempts) {
            if (llmRes.rawContent) {
              messages.push({ role: "assistant", content: llmRes.rawContent });
            }
            messages.push({
              role: "user",
              content: buildRetryUserMessage({
                reasonLabel: "Invalid structured output",
                details: reason,
                retryNumber: attemptNumber,
                maxRetries: config.maxRetries,
              }),
            });
          }
          continue;
        }

        // Save every generated Lean 4 file BEFORE any check or compilation
        const leanCode = normalizeLeanCode(llmRes.leanCode);
        const leanFilePath = path.join(specDir, `attempt-${attemptNumber}.lean`);
        writeFileSync(leanFilePath, leanCode, "utf8");

        const assistantContent = llmRes.rawContent ?? JSON.stringify({ lean_code: leanCode });

        // Case 3: Pre-compile `sorry` check (reject BEFORE invoking Lean compiler)
        const sorryRes = containsSorry(leanCode);
        if (sorryRes.hasSorry) {
          totalSorryRejections++;
          const lineInfo = sorryRes.lineNumbers.join(", ");
          const reason = `Generated Lean 4 code contains forbidden 'sorry' (line(s): ${lineInfo}). Rejected before compilation.`;
          const record: AttemptRecord = {
            attempt_number: attemptNumber,
            is_retry: isRetry,
            retry_number: retryNumber,
            status: "rejected_sorry",
            rejection_reason: reason,
            lean_file_path: path.relative(process.cwd(), leanFilePath),
            raw_response_path: rawResponsePath ? path.relative(process.cwd(), rawResponsePath) : null,
            sorry_check: {
              checked: true,
              has_sorry: true,
              line_numbers: sorryRes.lineNumbers,
              source: "static",
            },
            compile: {
              ran: false,
              timed_out: false,
              exit_code: null,
              signal: null,
              duration_ms: null,
              stdout: "",
              stderr: "",
              spawn_error: null,
            },
            axiom_check: emptyAxiomCheck(config.mainTheoremName),
            llm: {
              latency_ms: llmRes.latencyMs,
              finish_reason: llmRes.finishReason,
              usage: llmRes.usage,
              api_error: null,
            },
            timestamp,
          };
          attempts.push(record);
          finalStatus = record.status;
          finalRejectionReason = reason;
          logger.warn(
            `[${model.id}] [${spec.id}] Attempt ${attemptNumber} REJECTED (sorry, line(s) ${lineInfo}) -> saved ${record.lean_file_path}`,
          );
          logger.event("attempt", { model: model.id, spec_id: spec.id, ...record });

          if (attemptNumber < maxAttempts) {
            messages.push({ role: "assistant", content: assistantContent });
            messages.push({
              role: "user",
              content: buildRetryUserMessage({
                reasonLabel: "Forbidden keyword 'sorry' detected",
                details:
                  `Your code cannot contain 'sorry' (found on line(s): ${lineInfo}). ` +
                  "Replace every 'sorry' with a complete valid Lean 4 proof.",
                retryNumber: attemptNumber,
                maxRetries: config.maxRetries,
              }),
            });
          }
          continue;
        }

        // Case 4: Compile Lean 4 file with hard 30-second timeout
        const compileRes = await compileLeanFile(leanFilePath, {
          leanBin: config.leanBin,
          timeoutMs: config.compileTimeoutMs,
        });

        const relLeanPath = path.relative(process.cwd(), leanFilePath);
        const relRawPath = rawResponsePath ? path.relative(process.cwd(), rawResponsePath) : null;

        // 4a: Hard timeout
        if (compileRes.timedOut) {
          totalTimeouts++;
          const reason = `Lean 4 compilation exceeded hard timeout of ${config.compileTimeoutMs}ms (terminated after ${compileRes.durationMs}ms).`;
          const record: AttemptRecord = {
            attempt_number: attemptNumber,
            is_retry: isRetry,
            retry_number: retryNumber,
            status: "rejected_timeout",
            rejection_reason: reason,
            lean_file_path: relLeanPath,
            raw_response_path: relRawPath,
            sorry_check: { checked: true, has_sorry: false, line_numbers: [], source: null },
            compile: {
              ran: true,
              timed_out: true,
              exit_code: compileRes.exitCode,
              signal: compileRes.signal,
              duration_ms: compileRes.durationMs,
              stdout: compileRes.stdout,
              stderr: compileRes.stderr,
              spawn_error: compileRes.spawnError,
            },
            axiom_check: emptyAxiomCheck(config.mainTheoremName),
            llm: {
              latency_ms: llmRes.latencyMs,
              finish_reason: llmRes.finishReason,
              usage: llmRes.usage,
              api_error: null,
            },
            timestamp,
          };
          attempts.push(record);
          finalStatus = record.status;
          finalRejectionReason = reason;
          logger.warn(
            `[${model.id}] [${spec.id}] Attempt ${attemptNumber} REJECTED (hard timeout ${compileRes.durationMs}ms) -> saved ${relLeanPath}`,
          );
          logger.event("attempt", { model: model.id, spec_id: spec.id, ...record });

          if (attemptNumber < maxAttempts) {
            messages.push({ role: "assistant", content: assistantContent });
            messages.push({
              role: "user",
              content: buildRetryUserMessage({
                reasonLabel: `Compilation hard timeout (>${config.compileTimeoutMs / 1000}s)`,
                details:
                  `${reason}\nSimplify your proof or avoid expensive kernel reduction/tactics that hang compilation.`,
                retryNumber: attemptNumber,
                maxRetries: config.maxRetries,
              }),
            });
          }
          continue;
        }

        // 4b: Compiler reported `declaration uses 'sorry'` / ``uses `sorry` `` or `sorryAx`
        if (compilerOutputMentionsSorry(compileRes.stdout, compileRes.stderr)) {
          totalSorryRejections++;
          const compilerOut = combineCompilerOutput(compileRes.stdout, compileRes.stderr);
          const reason = "Lean 4 compiler output contains 'sorry' or 'sorryAx', which is strictly forbidden.";
          const record: AttemptRecord = {
            attempt_number: attemptNumber,
            is_retry: isRetry,
            retry_number: retryNumber,
            status: "rejected_sorry",
            rejection_reason: reason,
            lean_file_path: relLeanPath,
            raw_response_path: relRawPath,
            sorry_check: { checked: true, has_sorry: true, line_numbers: [], source: "compiler" },
            compile: {
              ran: true,
              timed_out: false,
              exit_code: compileRes.exitCode,
              signal: compileRes.signal,
              duration_ms: compileRes.durationMs,
              stdout: compileRes.stdout,
              stderr: compileRes.stderr,
              spawn_error: compileRes.spawnError,
            },
            axiom_check: emptyAxiomCheck(config.mainTheoremName),
            llm: {
              latency_ms: llmRes.latencyMs,
              finish_reason: llmRes.finishReason,
              usage: llmRes.usage,
              api_error: null,
            },
            timestamp,
          };
          attempts.push(record);
          finalStatus = record.status;
          finalRejectionReason = reason;
          logger.warn(
            `[${model.id}] [${spec.id}] Attempt ${attemptNumber} REJECTED (compiler detected 'sorry' / 'sorryAx') -> saved ${relLeanPath}`,
          );
          logger.event("attempt", { model: model.id, spec_id: spec.id, ...record });

          if (attemptNumber < maxAttempts) {
            messages.push({ role: "assistant", content: assistantContent });
            messages.push({
              role: "user",
              content: buildRetryUserMessage({
                reasonLabel: "Lean 4 compiler output contains 'sorry' or 'sorryAx'",
                details: compilerOut,
                retryNumber: attemptNumber,
                maxRetries: config.maxRetries,
              }),
            });
          }
          continue;
        }

        // 4c: Compile error (or spawn error)
        if (compileRes.spawnError !== null || compileRes.exitCode !== 0) {
          totalCompileErrors++;
          const compilerOut =
            compileRes.spawnError !== null
              ? `Spawn error: ${compileRes.spawnError}`
              : combineCompilerOutput(compileRes.stdout, compileRes.stderr);
          const reason =
            compileRes.spawnError !== null
              ? `Failed to run Lean compiler: ${compileRes.spawnError}`
              : `Lean 4 compilation failed with exit code ${compileRes.exitCode}: ${compilerOut}`;
          const record: AttemptRecord = {
            attempt_number: attemptNumber,
            is_retry: isRetry,
            retry_number: retryNumber,
            status: "rejected_compile_error",
            rejection_reason: reason,
            lean_file_path: relLeanPath,
            raw_response_path: relRawPath,
            sorry_check: { checked: true, has_sorry: false, line_numbers: [], source: null },
            compile: {
              ran: true,
              timed_out: false,
              exit_code: compileRes.exitCode,
              signal: compileRes.signal,
              duration_ms: compileRes.durationMs,
              stdout: compileRes.stdout,
              stderr: compileRes.stderr,
              spawn_error: compileRes.spawnError,
            },
            axiom_check: emptyAxiomCheck(config.mainTheoremName),
            llm: {
              latency_ms: llmRes.latencyMs,
              finish_reason: llmRes.finishReason,
              usage: llmRes.usage,
              api_error: null,
            },
            timestamp,
          };
          attempts.push(record);
          finalStatus = record.status;
          finalRejectionReason = reason;
          logger.warn(
            `[${model.id}] [${spec.id}] Attempt ${attemptNumber} REJECTED (compile exit=${compileRes.exitCode}, ${compileRes.durationMs}ms) -> saved ${relLeanPath}`,
          );
          logger.event("attempt", { model: model.id, spec_id: spec.id, ...record });

          if (attemptNumber < maxAttempts) {
            messages.push({ role: "assistant", content: assistantContent });
            messages.push({
              role: "user",
              content: buildRetryUserMessage({
                reasonLabel: `Lean 4 compilation failed (exit code ${compileRes.exitCode ?? "null"})`,
                details: compilerOut,
                retryNumber: attemptNumber,
                maxRetries: config.maxRetries,
              }),
            });
          }
          continue;
        }

        // 4d: Verify `#print axioms main_theorem`
        const axiomRes = await checkMainTheoremAxioms(leanCode, {
          leanBin: config.leanBin,
          timeoutMs: config.compileTimeoutMs,
          theoremName: config.mainTheoremName,
          allowedAxioms: config.allowedAxioms,
        });

        const axiomRecord: AttemptRecord["axiom_check"] = {
          ran: true,
          passed: axiomRes.passed,
          theorem_name: axiomRes.theoremName,
          axioms: axiomRes.axioms,
          disallowed_axioms: axiomRes.disallowedAxioms,
          timed_out: axiomRes.compile.timedOut,
          exit_code: axiomRes.compile.exitCode,
          duration_ms: axiomRes.compile.durationMs,
          stdout: axiomRes.compile.stdout,
          stderr: axiomRes.compile.stderr,
          spawn_error: axiomRes.compile.spawnError,
          failure_reason: axiomRes.failureReason,
        };

        if (!axiomRes.passed) {
          const reason = axiomRes.failureReason ?? "Axiom verification failed.";
          const failStatus: AttemptRecord["status"] =
            axiomRes.status === "passed" ? "rejected_missing_main_theorem" : axiomRes.status;

          if (failStatus === "rejected_timeout") totalTimeouts++;
          else if (failStatus === "rejected_sorry") totalSorryRejections++;
          else if (failStatus === "rejected_disallowed_axiom") totalDisallowedAxioms++;
          else totalMissingMainTheorem++;

          const record: AttemptRecord = {
            attempt_number: attemptNumber,
            is_retry: isRetry,
            retry_number: retryNumber,
            status: failStatus,
            rejection_reason: reason,
            lean_file_path: relLeanPath,
            raw_response_path: relRawPath,
            sorry_check: {
              checked: true,
              has_sorry: failStatus === "rejected_sorry",
              line_numbers: [],
              source: failStatus === "rejected_sorry" ? "compiler" : null,
            },
            compile: {
              ran: true,
              timed_out: false,
              exit_code: compileRes.exitCode,
              signal: compileRes.signal,
              duration_ms: compileRes.durationMs,
              stdout: compileRes.stdout,
              stderr: compileRes.stderr,
              spawn_error: compileRes.spawnError,
            },
            axiom_check: axiomRecord,
            llm: {
              latency_ms: llmRes.latencyMs,
              finish_reason: llmRes.finishReason,
              usage: llmRes.usage,
              api_error: null,
            },
            timestamp,
          };
          attempts.push(record);
          finalStatus = record.status;
          finalRejectionReason = reason;
          logger.warn(
            `[${model.id}] [${spec.id}] Attempt ${attemptNumber} REJECTED (${failStatus}) -> saved ${relLeanPath}`,
          );
          logger.event("attempt", { model: model.id, spec_id: spec.id, ...record });

          if (attemptNumber < maxAttempts) {
            const feedbackLabel =
              failStatus === "rejected_sorry"
                ? "Forbidden 'sorry' / 'sorryAx' detected in axiom check"
                : failStatus === "rejected_disallowed_axiom"
                  ? `Disallowed axiom(s) used by '${config.mainTheoremName}'`
                  : failStatus === "rejected_timeout"
                    ? `Axiom check hard timeout (>${config.compileTimeoutMs / 1000}s)`
                    : `'#print axioms ${config.mainTheoremName}' failed`;

            messages.push({ role: "assistant", content: assistantContent });
            messages.push({
              role: "user",
              content: buildRetryUserMessage({
                reasonLabel: feedbackLabel,
                details: reason,
                retryNumber: attemptNumber,
                maxRetries: config.maxRetries,
              }),
            });
          }
          continue;
        }

        // 4e: ACCEPTED!
        accepted = true;
        acceptedLeanFile = relLeanPath;
        finalStatus = "accepted";
        finalRejectionReason = null;

        const record: AttemptRecord = {
          attempt_number: attemptNumber,
          is_retry: isRetry,
          retry_number: retryNumber,
          status: "accepted",
          rejection_reason: null,
          lean_file_path: relLeanPath,
          raw_response_path: relRawPath,
          sorry_check: { checked: true, has_sorry: false, line_numbers: [], source: null },
          compile: {
            ran: true,
            timed_out: false,
            exit_code: 0,
            signal: compileRes.signal,
            duration_ms: compileRes.durationMs,
            stdout: compileRes.stdout,
            stderr: compileRes.stderr,
            spawn_error: null,
          },
          axiom_check: axiomRecord,
          llm: {
            latency_ms: llmRes.latencyMs,
            finish_reason: llmRes.finishReason,
            usage: llmRes.usage,
            api_error: null,
          },
          timestamp,
        };
        attempts.push(record);

        inspectData.models[model.id]![spec.id] = {
          id: spec.id,
          category: spec.category,
          model: model.id,
          lean_file: relLeanPath,
          lean_code: leanCode,
          attempts_used: attemptNumber,
          retries_used: retryNumber,
          compile_duration_ms: compileRes.durationMs,
          axioms: axiomRes.axioms,
          accepted_at: timestamp,
        };
        persistInspect();

        logger.info(
          `[${model.id}] [${spec.id}] Attempt ${attemptNumber} ACCEPTED (${compileRes.durationMs}ms, axioms=[${axiomRes.axioms.join(", ")}]) -> saved ${relLeanPath}`,
        );
        logger.event("attempt", { model: model.id, spec_id: spec.id, ...record });
        break;
      }

      const specResult: SpecRunResult = {
        id: spec.id,
        category: spec.category,
        model: model.id,
        accepted,
        final_status: finalStatus,
        attempts_used: attempts.length,
        retries_used: Math.max(0, attempts.length - 1),
        accepted_lean_file: acceptedLeanFile,
        final_rejection_reason: finalRejectionReason,
        attempts,
      };
      specResults.push(specResult);
      logger.event("spec_complete", {
        model: model.id,
        spec_id: spec.id,
        accepted,
        final_status: finalStatus,
        attempts_used: attempts.length,
      });
    }

    const acceptedCount = specResults.filter((s) => s.accepted).length;
    const modelSummary: ModelRunSummary = {
      model,
      settings: config.modelSettings,
      total_specs: specs.length,
      accepted_count: acceptedCount,
      failed_count: specs.length - acceptedCount,
      total_attempts: totalAttempts,
      total_sorry_rejections: totalSorryRejections,
      total_compile_errors: totalCompileErrors,
      total_missing_main_theorem: totalMissingMainTheorem,
      total_disallowed_axioms: totalDisallowedAxioms,
      total_timeouts: totalTimeouts,
      total_api_errors: totalApiErrors,
      total_invalid_outputs: totalInvalidOutputs,
      duration_ms: Date.now() - modelStartMs,
      specs: specResults,
    };
    modelSummaries.push(modelSummary);

    logger.info(
      `=== Model complete: ${model.id} | accepted ${acceptedCount}/${specs.length} | sorry=${totalSorryRejections} compile_err=${totalCompileErrors} missing_main=${totalMissingMainTheorem} bad_axiom=${totalDisallowedAxioms} timeout=${totalTimeouts} api_err=${totalApiErrors} ===`,
    );
    logger.event("model_complete", {
      model: model.id,
      accepted_count: acceptedCount,
      failed_count: specs.length - acceptedCount,
      total_attempts: totalAttempts,
      total_sorry_rejections: totalSorryRejections,
      total_compile_errors: totalCompileErrors,
      total_missing_main_theorem: totalMissingMainTheorem,
      total_disallowed_axioms: totalDisallowedAxioms,
      total_timeouts: totalTimeouts,
      duration_ms: modelSummary.duration_ms,
    });
  }

  const finishedAt = new Date().toISOString();
  const summary: RunSummary = {
    run_id: runId,
    started_at: startedAt,
    finished_at: finishedAt,
    specs_path: path.relative(process.cwd(), config.specsPath),
    inspect_path: path.relative(process.cwd(), config.inspectPath),
    base_url: config.baseUrl,
    lean_bin: config.leanBin,
    lean_version: leanVersion,
    max_retries: config.maxRetries,
    max_attempts_per_spec: maxAttempts,
    compile_timeout_ms: config.compileTimeoutMs,
    main_theorem_name: config.mainTheoremName,
    allowed_axioms: [...config.allowedAxioms],
    constant_model_settings: config.modelSettings,
    models_order: config.models.map((m) => m.id),
    models: modelSummaries,
  };

  writeJsonAtomic(summaryPath, summary);
  logger.info(`Run finished. Summary: ${path.relative(process.cwd(), summaryPath)}`);
  logger.info(`Accepted solutions saved to: ${path.relative(process.cwd(), config.inspectPath)}`);
  return summary;
}
