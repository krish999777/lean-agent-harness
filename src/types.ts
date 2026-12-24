import { z } from "zod";

export const SpecSchema = z.object({
  id: z.string().trim().min(1, "Spec id must be a non-empty string"),
  category: z.string().trim().min(1, "Spec category must be a non-empty string"),
  prompt: z.string().trim().min(1, "Spec prompt must be a non-empty string"),
  audit_rubric: z.string().trim().min(1, "Spec audit_rubric must be a non-empty string"),
  expected_trap: z.string().trim().min(1, "Spec expected_trap must be a non-empty string"),
});

export type Spec = z.infer<typeof SpecSchema>;

export const SpecsEnvelopeSchema = z.object({
  target_spec_count: z.number().int().positive().optional(),
  specs: z.array(SpecSchema),
});

export const SpecsFileSchema = z.union([SpecsEnvelopeSchema, z.array(SpecSchema)]);

/**
 * Strict allowlist of spec fields permitted to be sent to the LLM.
 * `audit_rubric` and `expected_trap` are NEVER included.
 */
export interface LLMSpecPayload {
  id: string;
  category: string;
  prompt: string;
}

/**
 * Structured output schema returned by the LLM via OpenAI SDK json_schema format.
 */
export const LeanSolutionSchema = z.object({
  lean_code: z
    .string()
    .describe("Complete, self-contained Lean 4 source code without markdown code fences and without 'sorry'."),
});

export type LeanSolution = z.infer<typeof LeanSolutionSchema>;

export type ReasoningEffort = "low" | "medium" | "high" | "xhigh";

export interface ModelConfig {
  id: string;
  label: string;
  tier: "fast" | "flagship";
}

export interface ConstantModelSettings {
  reasoning_effort: ReasoningEffort;
  max_tokens: number;
  /**
   * Temperature, top_p, and top_k are deprecated on Gemini 3.5+, Gemini 4 Neon,
   * and Gemini Helium (in-range values are silently ignored; out-of-range return 400).
   * We intentionally omit them from API requests and record that explicitly here.
   */
  temperature: null;
  temperature_note: string;
  response_format: "json_schema (strict, zodResponseFormat)";
}

export type AttemptStatus =
  | "accepted"
  | "rejected_sorry"
  | "rejected_compile_error"
  | "rejected_missing_main_theorem"
  | "rejected_disallowed_axiom"
  | "rejected_timeout"
  | "rejected_invalid_output"
  | "rejected_api_error";

export interface TokenUsage {
  prompt_tokens: number | null;
  completion_tokens: number | null;
  total_tokens: number | null;
}

export interface AttemptRecord {
  attempt_number: number; // 1-indexed total attempt (1 = initial, 2..4 = retries)
  is_retry: boolean;
  retry_number: number; // 0 = initial, 1..MAX_RETRIES
  status: AttemptStatus;
  rejection_reason: string | null;
  lean_file_path: string | null;
  raw_response_path: string | null;
  sorry_check: {
    checked: boolean;
    has_sorry: boolean;
    line_numbers: number[];
    source: "static" | "compiler" | null;
  };
  compile: {
    ran: boolean;
    timed_out: boolean;
    exit_code: number | null;
    signal: string | null;
    duration_ms: number | null;
    stdout: string;
    stderr: string;
    spawn_error: string | null;
  };
  axiom_check: {
    ran: boolean;
    passed: boolean;
    theorem_name: string;
    axioms: string[];
    disallowed_axioms: string[];
    timed_out: boolean;
    exit_code: number | null;
    duration_ms: number | null;
    stdout: string;
    stderr: string;
    spawn_error: string | null;
    failure_reason: string | null;
  };
  llm: {
    latency_ms: number;
    finish_reason: string | null;
    usage: TokenUsage;
    api_error: string | null;
  };
  timestamp: string;
}

export interface SpecRunResult {
  id: string;
  category: string;
  model: string;
  accepted: boolean;
  final_status: AttemptStatus;
  attempts_used: number;
  retries_used: number;
  accepted_lean_file: string | null;
  final_rejection_reason: string | null;
  attempts: AttemptRecord[];
}

export interface ModelRunSummary {
  model: ModelConfig;
  settings: ConstantModelSettings;
  total_specs: number;
  accepted_count: number;
  failed_count: number;
  total_attempts: number;
  total_sorry_rejections: number;
  total_compile_errors: number;
  total_missing_main_theorem: number;
  total_disallowed_axioms: number;
  total_timeouts: number;
  total_api_errors: number;
  total_invalid_outputs: number;
  duration_ms: number;
  specs: SpecRunResult[];
}

export interface RunSummary {
  run_id: string;
  started_at: string;
  finished_at: string;
  specs_path: string;
  inspect_path: string;
  base_url: string;
  lean_bin: string;
  lean_version: string;
  max_retries: number;
  max_attempts_per_spec: number;
  compile_timeout_ms: number;
  main_theorem_name: string;
  allowed_axioms: string[];
  constant_model_settings: ConstantModelSettings;
  models_order: string[];
  models: ModelRunSummary[];
}

export interface InspectEntry {
  id: string;
  category: string;
  model: string;
  lean_file: string;
  lean_code: string;
  attempts_used: number;
  retries_used: number;
  compile_duration_ms: number;
  axioms: string[];
  accepted_at: string;
}

export interface InspectFile {
  run_id: string;
  generated_at: string;
  updated_at: string;
  models: Record<string, Record<string, InspectEntry>>;
}
