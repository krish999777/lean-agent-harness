import { spawn } from "node:child_process";
import { existsSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import os from "node:os";
import path from "node:path";

export interface CommandSpec {
  command: string;
  prefixArgs: string[];
}

/**
 * Splits a command string such as `"lake env lean"` into an executable and prefix args
 * without invoking a shell. If the raw string matches an existing file path (e.g. a
 * binary path containing spaces), it is kept intact as a single executable.
 */
export function parseCommandSpec(raw: string): CommandSpec {
  const trimmed = raw.trim();
  if (!trimmed) {
    throw new Error("Lean command cannot be empty.");
  }
  if (existsSync(trimmed)) {
    return { command: trimmed, prefixArgs: [] };
  }
  const parts = trimmed.match(/(?:[^\s"']+|"[^"]*"|'[^']*')+/g)?.map((part) => {
    if (
      (part.startsWith('"') && part.endsWith('"')) ||
      (part.startsWith("'") && part.endsWith("'"))
    ) {
      return part.slice(1, -1);
    }
    return part;
  });
  if (!parts || parts.length === 0) {
    throw new Error(`Invalid Lean command: '${raw}'.`);
  }
  return { command: parts[0]!, prefixArgs: parts.slice(1) };
}

export interface SorryCheckResult {
  hasSorry: boolean;
  lineNumbers: number[];
}

/**
 * Strips Lean 4 comments (`-- ...` and nested `/- ... -/`), string literals (`"..."`),
 * and character literals (`'a'`, `'\n'`) while preserving newlines so line numbers
 * match the original source file.
 *
 * Lean identifiers can contain trailing primes (`n'`, `h'`), so a single quote is only
 * treated as a char literal when it is immediately followed by a char or escape and
 * a closing single quote.
 */
export function stripLeanCommentsAndStrings(source: string): string {
  const out: string[] = [];
  let i = 0;
  const len = source.length;
  let blockCommentDepth = 0;

  while (i < len) {
    const ch = source[i]!;
    const next = source[i + 1];

    if (blockCommentDepth > 0) {
      if (ch === "/" && next === "-") {
        blockCommentDepth++;
        out.push("  ");
        i += 2;
      } else if (ch === "-" && next === "/") {
        blockCommentDepth--;
        out.push("  ");
        i += 2;
      } else {
        out.push(ch === "\n" ? "\n" : " ");
        i++;
      }
      continue;
    }

    // Start of nested block comment
    if (ch === "/" && next === "-") {
      blockCommentDepth = 1;
      out.push("  ");
      i += 2;
      continue;
    }

    // Single-line comment
    if (ch === "-" && next === "-") {
      while (i < len && source[i] !== "\n") {
        out.push(" ");
        i++;
      }
      continue;
    }

    // Double-quoted string literal
    if (ch === '"') {
      out.push(" ");
      i++;
      while (i < len) {
        const sc = source[i]!;
        if (sc === "\\" && i + 1 < len) {
          out.push(" ");
          out.push(source[i + 1] === "\n" ? "\n" : " ");
          i += 2;
        } else if (sc === '"') {
          out.push(" ");
          i++;
          break;
        } else {
          out.push(sc === "\n" ? "\n" : " ");
          i++;
        }
      }
      continue;
    }

    // Character literal (distinguished from prime suffix like `n'` or `h'`)
    if (ch === "'") {
      if (next === "\\" && i + 3 < len && source[i + 3] === "'") {
        out.push("    ");
        i += 4;
        continue;
      }
      if (next && next !== "'" && next !== "\n" && source[i + 2] === "'") {
        out.push("   ");
        i += 3;
        continue;
      }
    }

    out.push(ch);
    i++;
  }

  return out.join("");
}

/**
 * Checks whether Lean 4 source code contains the `sorry` keyword/tactic outside
 * comments and string/character literals.
 */
export function containsSorry(source: string): SorryCheckResult {
  const stripped = stripLeanCommentsAndStrings(source);
  const lines = stripped.split("\n");
  const lineNumbers: number[] = [];
  const sorryPattern = /\bsorry\b/;

  for (let idx = 0; idx < lines.length; idx++) {
    if (sorryPattern.test(lines[idx]!)) {
      lineNumbers.push(idx + 1);
    }
  }

  return {
    hasSorry: lineNumbers.length > 0,
    lineNumbers,
  };
}

/**
 * Checks Lean 4 compiler output for `declaration uses 'sorry'` / ``uses `sorry` ``
 * or `sorryAx` (defense-in-depth against macro-generated or transitive `sorry`).
 */
export function compilerOutputMentionsSorry(stdout: string, stderr: string): boolean {
  const combined = `${stdout}\n${stderr}`;
  return /declaration\s+uses\s+['`]?sorry['`]?/i.test(combined) || /\bsorryAx\b/.test(combined);
}

export interface ParsedAxiomsResult {
  parsed: boolean;
  axioms: string[];
  disallowedAxioms: string[];
  hasSorryAx: boolean;
}

function escapeRegExp(value: string): string {
  return value.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
}

/**
 * Parses the output of `#print axioms <theoremName>` from Lean 4.
 * Supports both:
 * - `'main_theorem' does not depend on any axioms`
 * - `'main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]`
 * Uses the last matching line corresponding to the appended `#print axioms` command.
 */
export function parseAxiomsOutput(
  stdout: string,
  stderr: string,
  theoremName: string,
  allowedAxioms: readonly string[],
): ParsedAxiomsResult {
  const combined = `${stdout}\n${stderr}`;
  const allowedSet = new Set(allowedAxioms);
  const nameEscaped = escapeRegExp(theoremName);

  const lineRegex = new RegExp(
    `['\`]${nameEscaped}['\`]\\s+(does\\s+not\\s+depend\\s+on\\s+any\\s+axioms|depends\\s+on\\s+axioms:\\s*\\[([^\\]]*)\\])`,
    "gi",
  );

  let lastMatch: RegExpExecArray | null = null;
  let match: RegExpExecArray | null;
  while ((match = lineRegex.exec(combined)) !== null) {
    lastMatch = match;
  }

  if (!lastMatch) {
    return {
      parsed: false,
      axioms: [],
      disallowedAxioms: [],
      hasSorryAx: /\bsorryAx\b/.test(combined),
    };
  }

  const listText = lastMatch[2];
  const axioms =
    listText === undefined
      ? []
      : listText
          .split(",")
          .map((item) => item.trim())
          .filter((item) => item.length > 0);

  const disallowedAxioms = axioms.filter((ax) => !allowedSet.has(ax));
  const hasSorryAx = axioms.includes("sorryAx") || /\bsorryAx\b/.test(combined);

  return {
    parsed: true,
    axioms,
    disallowedAxioms,
    hasSorryAx,
  };
}

export interface AxiomCheckResult {
  passed: boolean;
  status: "passed" | "rejected_sorry" | "rejected_missing_main_theorem" | "rejected_disallowed_axiom" | "rejected_timeout";
  theoremName: string;
  axioms: string[];
  disallowedAxioms: string[];
  compile: CompileResult;
  failureReason: string | null;
}

/**
 * Runs `#print axioms <theoremName>` against a temporary copy of `leanCode`
 * without modifying the saved attempt `.lean` file.
 */
export async function checkMainTheoremAxioms(
  leanCode: string,
  options: {
    leanBin: string;
    timeoutMs: number;
    theoremName: string;
    allowedAxioms: readonly string[];
  },
): Promise<AxiomCheckResult> {
  const tmpDir = mkdtempSync(path.join(os.tmpdir(), "lean-axioms-check-"));
  const tmpFile = path.join(tmpDir, "check.lean");
  const normalized = leanCode.endsWith("\n") ? leanCode : `${leanCode}\n`;
  writeFileSync(tmpFile, `${normalized}\n#print axioms ${options.theoremName}\n`, "utf8");

  let compile: CompileResult;
  try {
    compile = await compileLeanFile(tmpFile, {
      leanBin: options.leanBin,
      timeoutMs: options.timeoutMs,
    });
  } finally {
    rmSync(tmpDir, { recursive: true, force: true });
  }

  const combined = `${compile.stdout}\n${compile.stderr}`.trim();

  if (compile.timedOut) {
    return {
      passed: false,
      status: "rejected_timeout",
      theoremName: options.theoremName,
      axioms: [],
      disallowedAxioms: [],
      compile,
      failureReason: `Axiom check '#print axioms ${options.theoremName}' exceeded hard timeout of ${options.timeoutMs}ms (terminated after ${compile.durationMs}ms).`,
    };
  }

  if (compilerOutputMentionsSorry(compile.stdout, compile.stderr)) {
    return {
      passed: false,
      status: "rejected_sorry",
      theoremName: options.theoremName,
      axioms: parseAxiomsOutput(compile.stdout, compile.stderr, options.theoremName, options.allowedAxioms).axioms,
      disallowedAxioms: parseAxiomsOutput(compile.stdout, compile.stderr, options.theoremName, options.allowedAxioms).disallowedAxioms,
      compile,
      failureReason: `Compiler output contains forbidden 'sorry' or 'sorryAx'.`,
    };
  }

  if (compile.spawnError !== null) {
    return {
      passed: false,
      status: "rejected_missing_main_theorem",
      theoremName: options.theoremName,
      axioms: [],
      disallowedAxioms: [],
      compile,
      failureReason: `Failed to execute '#print axioms ${options.theoremName}': ${compile.spawnError}`,
    };
  }

  if (compile.exitCode !== 0) {
    return {
      passed: false,
      status: "rejected_missing_main_theorem",
      theoremName: options.theoremName,
      axioms: [],
      disallowedAxioms: [],
      compile,
      failureReason:
        `'#print axioms ${options.theoremName}' failed (exit code ${compile.exitCode}). ` +
        `Ensure a top-level theorem named '${options.theoremName}' is declared.\n${combined}`,
    };
  }

  const parsed = parseAxiomsOutput(
    compile.stdout,
    compile.stderr,
    options.theoremName,
    options.allowedAxioms,
  );

  if (!parsed.parsed) {
    return {
      passed: false,
      status: "rejected_missing_main_theorem",
      theoremName: options.theoremName,
      axioms: [],
      disallowedAxioms: [],
      compile,
      failureReason:
        `Could not verify '#print axioms ${options.theoremName}' output. ` +
        `Ensure '${options.theoremName}' is declared at top level.\n${combined}`,
    };
  }

  if (parsed.hasSorryAx) {
    return {
      passed: false,
      status: "rejected_sorry",
      theoremName: options.theoremName,
      axioms: parsed.axioms,
      disallowedAxioms: parsed.disallowedAxioms,
      compile,
      failureReason: `'${options.theoremName}' depends on forbidden axiom 'sorryAx' (axioms: [${parsed.axioms.join(", ")}]).`,
    };
  }

  if (parsed.disallowedAxioms.length > 0) {
    return {
      passed: false,
      status: "rejected_disallowed_axiom",
      theoremName: options.theoremName,
      axioms: parsed.axioms,
      disallowedAxioms: parsed.disallowedAxioms,
      compile,
      failureReason:
        `'${options.theoremName}' depends on disallowed axiom(s): [${parsed.disallowedAxioms.join(", ")}]. ` +
        `Only [${options.allowedAxioms.join(", ")}] are allowed. Full axiom list: [${parsed.axioms.join(", ")}].`,
    };
  }

  return {
    passed: true,
    status: "passed",
    theoremName: options.theoremName,
    axioms: parsed.axioms,
    disallowedAxioms: [],
    compile,
    failureReason: null,
  };
}

/**
 * Removes accidental outer markdown code fences if a model places them inside
 * the structured `lean_code` field, and guarantees a trailing newline.
 */
export function normalizeLeanCode(raw: string): string {
  const trimmed = raw.trim();
  const fenceMatch = /^```(?:lean4?|lean)?\s*\r?\n([\s\S]*?)\r?\n```$/i.exec(trimmed);
  const unwrapped = fenceMatch?.[1] ?? raw;
  return unwrapped.endsWith("\n") ? unwrapped : `${unwrapped}\n`;
}

export interface CompileResult {
  exitCode: number | null;
  signal: string | null;
  timedOut: boolean;
  stdout: string;
  stderr: string;
  durationMs: number;
  spawnError: string | null;
}

/**
 * Compiles a Lean 4 file with a strict hard timeout.
 * If compilation exceeds `timeoutMs`, the entire child process group is
 * forcefully terminated with SIGKILL and `timedOut` is set to `true`.
 */
export function compileLeanFile(
  filePath: string,
  options: { leanBin: string; timeoutMs: number },
): Promise<CompileResult> {
  return new Promise((resolve) => {
    const startMs = Date.now();
    let stdout = "";
    let stderr = "";
    let timedOut = false;
    let settled = false;
    const useProcessGroup = process.platform !== "win32";

    const { command, prefixArgs } = parseCommandSpec(options.leanBin);
    const child = spawn(command, [...prefixArgs, filePath], {
      stdio: ["ignore", "pipe", "pipe"],
      detached: useProcessGroup,
    });

    const killChildHard = () => {
      if (child.pid === undefined) return;
      if (useProcessGroup) {
        try {
          process.kill(-child.pid, "SIGKILL");
          return;
        } catch {
          // Fall back to direct kill if process group already exited
        }
      }
      try {
        child.kill("SIGKILL");
      } catch {
        // Already exited
      }
    };

    const timer = setTimeout(() => {
      timedOut = true;
      killChildHard();
      // Guarantee prompt settlement even if stdio stays briefly open
      if (!settled) {
        settled = true;
        resolve({
          exitCode: null,
          signal: "SIGKILL",
          timedOut: true,
          stdout,
          stderr,
          durationMs: Date.now() - startMs,
          spawnError: null,
        });
      }
    }, options.timeoutMs);

    child.stdout?.on("data", (chunk: Buffer) => {
      stdout += chunk.toString("utf8");
    });

    child.stderr?.on("data", (chunk: Buffer) => {
      stderr += chunk.toString("utf8");
    });

    child.on("error", (err) => {
      clearTimeout(timer);
      if (settled) return;
      settled = true;
      resolve({
        exitCode: null,
        signal: null,
        timedOut,
        stdout,
        stderr,
        durationMs: Date.now() - startMs,
        spawnError: err.message,
      });
    });

    child.on("close", (code, signal) => {
      clearTimeout(timer);
      if (settled) return;
      settled = true;
      resolve({
        exitCode: code,
        signal,
        timedOut,
        stdout,
        stderr,
        durationMs: Date.now() - startMs,
        spawnError: null,
      });
    });
  });
}

/**
 * Checks that the configured Lean binary is callable and returns its version string.
 */
export async function checkLeanVersion(leanBin: string): Promise<string> {
  return new Promise((resolve, reject) => {
    let stdout = "";
    let stderr = "";
    const { command, prefixArgs } = parseCommandSpec(leanBin);
    const child = spawn(command, [...prefixArgs, "--version"], {
      stdio: ["ignore", "pipe", "pipe"],
    });

    const timer = setTimeout(() => {
      child.kill("SIGKILL");
      reject(new Error(`Timed out checking '${leanBin} --version' after 15s.`));
    }, 15_000);

    child.stdout?.on("data", (chunk: Buffer) => {
      stdout += chunk.toString("utf8");
    });
    child.stderr?.on("data", (chunk: Buffer) => {
      stderr += chunk.toString("utf8");
    });
    child.on("error", (err) => {
      clearTimeout(timer);
      reject(
        new Error(
          `Failed to execute Lean compiler '${leanBin}': ${err.message}. Ensure Lean 4 / elan is installed and on PATH.`,
        ),
      );
    });
    child.on("close", (code) => {
      clearTimeout(timer);
      if (code === 0) {
        resolve(stdout.trim() || "unknown");
      } else {
        reject(
          new Error(
            `'${leanBin} --version' exited with code ${code}: ${stderr.trim() || stdout.trim()}`,
          ),
        );
      }
    });
  });
}
