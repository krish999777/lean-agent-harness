import path from "node:path";
import type { ConstantModelSettings, ModelConfig } from "./types.js";

/**
 * Gemini OpenAI-compatible endpoint.
 * Docs: https://ai.google.dev/gemini-api/docs/openai
 */
export const DEFAULT_GEMINI_OPENAI_BASE_URL =
  "https://generativelanguage.googleapis.com/v1beta/openai/";

/**
 * Execution order strictly runs the smaller, faster model FIRST,
 * followed by the larger, stronger model SECOND.
 *
 * Verified model IDs from Gemini API docs:
 * - Gemini 4 Helium: `gemini-helium`
 * - Gemini 4 Neon:   `gemini-4-neon`
 */
export const MODELS: readonly ModelConfig[] = [
  {
    id: "gemini-3.5-flash-lite",
    label: "Gemini 3.5 flash lite",
    tier: "fast",
  },
  {
    id: "gemini-4-neon",
    label: "Gemini 4 Neon",
    tier: "flagship",
  },
] as const;

/**
 * Identical constant settings applied to BOTH models for fair comparison.
 *
 * Note on `temperature`:
 * Google's Gemini API deprecates `temperature`, `top_p`, and `top_k` on
 * Gemini 3.5+, Gemini 4 Neon (`gemini-4-neon`), and Gemini Helium (`gemini-helium`).
 * Passing in-range values is silently ignored; out-of-range values return HTTP 400.
 * Therefore we omit sampling params and hold `reasoning_effort` and `max_tokens` constant.
 *
 * Note on `reasoning_effort`:
 * Both models support `low`, `medium`, `high` (default), and `xhigh`.
 * (`minimal` is NOT supported on `gemini-4-neon` and returns 400.)
 */
export const CONSTANT_MODEL_SETTINGS: Readonly<ConstantModelSettings> = Object.freeze({
  reasoning_effort: "high",
  max_tokens: 32_768,
  temperature: null,
  temperature_note:
    "Omitted from API payload: deprecated on Gemini 4 Neon and Gemini Helium (silently ignored if in range, HTTP 400 if out of range).",
  response_format: "json_schema (strict, zodResponseFormat)",
});

/**
 * Maximum number of retries after the initial attempt fails.
 * Total max attempts per (model, spec) = 1 + MAX_RETRIES = 4.
 */
export const MAX_RETRIES = 3;

/** Hard timeout for Lean 4 compilation in milliseconds (30 seconds). */
export const COMPILE_TIMEOUT_MS = 30_000;

/** Cap error text sent back to the LLM on retry (full output is always saved to logs). */
export const MAX_ERROR_FEEDBACK_CHARS = 12_000;

/** Required top-level theorem name checked via `#print axioms`. */
export const MAIN_THEOREM_NAME = "main_theorem";

/** Only these standard Lean 4 axioms are permitted for `main_theorem`. */
export const ALLOWED_AXIOMS: readonly string[] = Object.freeze([
  "propext",
  "Classical.choice",
  "Quot.sound",
]);

export const SYSTEM_PROMPT = [
  "You are an expert Lean 4 formal verification engineer.",
  "Generate a complete, self-contained Lean 4 source file that satisfies the provided specification.",
  "Strict rules:",
  `1. Declare the primary theorem at top level with the exact name \`${MAIN_THEOREM_NAME}\`.`,
  "2. Never use `sorry`, `sorryAx`, or custom axioms anywhere in the code or proofs.",
  `3. \`#print axioms ${MAIN_THEOREM_NAME}\` must only list axioms from [${ALLOWED_AXIOMS.join(", ")}] (or no axioms at all).`,
  "4. Return valid Lean 4 code that compiles cleanly with zero errors.",
  "5. Do not wrap the code in markdown fences inside the `lean_code` JSON field.",
  "6. Include all required definitions, lemmas, and theorems in the single file.",
  "7. When given a rejection reason or Lean 4 compiler error, fix the issue and return the full corrected Lean 4 file.",
].join("\n");

export interface HarnessConfig {
  apiKey: string;
  baseUrl: string;
  leanBin: string;
  specsPath: string;
  inspectPath: string;
  runsDir: string;
  dryRun: boolean;
  models: readonly ModelConfig[];
  modelSettings: Readonly<ConstantModelSettings>;
  maxRetries: number;
  compileTimeoutMs: number;
  mainTheoremName: string;
  allowedAxioms: readonly string[];
}

export function parseCliArgs(argv: string[]): {
  dryRun: boolean;
  specsPath?: string;
  inspectPath?: string;
  runsDir?: string;
  leanBin?: string;
  baseUrl?: string;
} {
  const result: {
    dryRun: boolean;
    specsPath?: string;
    inspectPath?: string;
    runsDir?: string;
    leanBin?: string;
    baseUrl?: string;
  } = { dryRun: false };

  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === "--dry-run") {
      result.dryRun = true;
    } else if (arg === "--specs" && argv[i + 1]) {
      result.specsPath = argv[++i];
    } else if (arg === "--inspect" && argv[i + 1]) {
      result.inspectPath = argv[++i];
    } else if (arg === "--runs-dir" && argv[i + 1]) {
      result.runsDir = argv[++i];
    } else if (arg === "--lean-bin" && argv[i + 1]) {
      result.leanBin = argv[++i];
    } else if (arg === "--base-url" && argv[i + 1]) {
      result.baseUrl = argv[++i];
    } else if (arg === "--help" || arg === "-h") {
      console.log(
        [
          "Usage: npm start -- [options]",
          "",
          "Options:",
          "  --dry-run          Validate specs and Lean toolchain without calling the API",
          "  --specs <path>     Path to specs JSON file (default: specs.json)",
          "  --inspect <path>   Path to output inspect.json (default: inspect.json)",
          "  --runs-dir <path>  Directory for saved Lean files and logs (default: runs)",
          "  --lean-bin <cmd>   Lean 4 compile command (default: lake env lean)",
          "  --base-url <url>   Override Gemini OpenAI-compatible base URL",
          "  -h, --help         Show this help text",
        ].join("\n"),
      );
      process.exit(0);
    } else if (arg?.startsWith("-")) {
      throw new Error(`Unknown CLI flag: ${arg}. Pass --help for usage.`);
    }
  }

  return result;
}

export function loadConfig(argv: string[] = process.argv.slice(2)): HarnessConfig {
  const args = parseCliArgs(argv);
  const apiKey = process.env.GEMINI_API_KEY?.trim() ?? "";
  if (!args.dryRun && !apiKey) {
    throw new Error(
      "Missing GEMINI_API_KEY environment variable. Copy .env.example to .env and set GEMINI_API_KEY, or run with --dry-run.",
    );
  }

  const cwd = process.cwd();
  return {
    apiKey,
    baseUrl:
      args.baseUrl ??
      process.env.GEMINI_OPENAI_BASE_URL?.trim() ??
      DEFAULT_GEMINI_OPENAI_BASE_URL,
    leanBin: args.leanBin ?? process.env.LEAN_BIN?.trim() ?? "lake env lean",
    specsPath: path.resolve(
      cwd,
      args.specsPath ?? process.env.SPECS_PATH?.trim() ?? "specs.json",
    ),
    inspectPath: path.resolve(
      cwd,
      args.inspectPath ?? process.env.INSPECT_PATH?.trim() ?? "inspect.json",
    ),
    runsDir: path.resolve(
      cwd,
      args.runsDir ?? process.env.RUNS_DIR?.trim() ?? "runs",
    ),
    dryRun: args.dryRun,
    models: MODELS,
    modelSettings: CONSTANT_MODEL_SETTINGS,
    maxRetries: MAX_RETRIES,
    compileTimeoutMs: COMPILE_TIMEOUT_MS,
    mainTheoremName: MAIN_THEOREM_NAME,
    allowedAxioms: ALLOWED_AXIOMS,
  };
}
