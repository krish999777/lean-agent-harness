# LLM Lean 4 Harness

Node.js + TypeScript evaluation harness using the official **OpenAI SDK** against Google's **Gemini OpenAI-compatible endpoint** to generate, check, compile, retry, and log Lean 4 solutions across two models in a single run.

## Models & Constant Settings

In every run, the harness executes the **smaller, faster model first**, then the **larger model second**:

1. **Gemini 4 Helium** (`gemini-helium`)
2. **Gemini 4 Neon** (`gemini-4-neon`)

Endpoint: `https://generativelanguage.googleapis.com/v1beta/openai/`

### Parameter Notes (Verified from Gemini API Docs)
- **`temperature`, `top_p`, and `top_k`** are deprecated on Gemini 3.5+, Gemini 4 Neon (`gemini-4-neon`), and Gemini Helium (`gemini-helium`) — in-range values are silently ignored and out-of-range values return HTTP `400`. They are therefore omitted from API requests and explicitly recorded as omitted in logs.
- **`reasoning_effort`**: Held strictly constant at `"high"` across both models (supported by both; `"minimal"` is invalid on `gemini-4-neon`).
- **`max_tokens`**: Held strictly constant at `32768` across both models (within the 64K default synchronous output limit).
- **Structured Outputs**: Enabled via `zodResponseFormat` (`json_schema`, `strict: true`) with schema `{ lean_code: string }`. This cleanly separates Lean 4 source code from prose and markdown fences.

## Spec Format (`specs.json`)

`specs.json` is set up with `target_spec_count: 25` and contains **one demo spec** (`DEMO-001`) showing the exact schema:

```json
{
  "target_spec_count": 25,
  "specs": [
    {
      "id": "DEMO-001",
      "category": "nat_arithmetic",
      "prompt": "...",
      "audit_rubric": "...",
      "expected_trap": "..."
    }
  ]
}
```

- Only `id`, `category`, and `prompt` are sent to the LLM (`toLLMPromptPayload` in [src/llmClient.ts](src/llmClient.ts)).
- `audit_rubric` and `expected_trap` are **never** sent to the LLM.
- Both `{ target_spec_count, specs: [...] }` and a bare array `[...]` are accepted.

## Verification & Retry Flow

For each `(model, spec)` pair:
1. Initial generation (attempt 1) + up to **3 retries** (attempts 2–4; `MAX_RETRIES = 3`).
2. Save **every** generated Lean 4 file to `runs/<runId>/lean/<model>/<specId>/attempt-<N>.lean`.
3. **Pre-compile `sorry` check**: Comment- and string-aware scanner checks for `\bsorry\b`. If found, the file is **rejected before compilation** and sent back to the LLM with the rejection reason and line numbers.
4. **Hard 30-second compile timeout**: Runs `lake env lean <file>` in its own process group. If compilation exceeds `30000ms`, the process group is forcefully killed (`SIGKILL`), logged as a failure (`rejected_timeout`), and sent back to the LLM to retry.
5. **Compiler `sorry` / `sorryAx` & `#print axioms main_theorem` check**:
   - Compiler output is rejected if it contains `declaration uses 'sorry'` (or backtick variant) or `sorryAx`.
   - A temporary copy appends `#print axioms main_theorem` (keeping the saved `.lean` file untouched).
   - Rejected if `#print axioms main_theorem` fails (e.g., `main_theorem` was renamed or omitted) or lists any axiom outside `[propext, Classical.choice, Quot.sound]`.
6. If compilation exits with code `0`, no `sorry`/`sorryAx` is detected, and `#print axioms main_theorem` passes, the solution is saved under its model and spec ID in **`inspect.json`** (and snapshotted to `runs/<runId>/inspect.json`).
7. On any failure above, the exact reason and compiler/axiom output are logged and sent back to the LLM to retry (up to 3 times).

## Outputs & Logging

- `inspect.json` — all accepted Lean 4 solutions keyed by model ID and spec ID (updated incrementally as specs pass).
- `runs/<runId>/inspect.json` — immutable snapshot of `inspect.json` for that run.
- `runs/<runId>/lean/<model>/<specId>/attempt-<N>.lean` — every generated Lean 4 file (accepted and rejected).
- `runs/<runId>/lean/<model>/<specId>/attempt-<N>.response.json` — raw structured JSON responses returned by the model.
- `runs/<runId>/logs/run.log` — timestamped human-readable execution log.
- `runs/<runId>/logs/events.jsonl` — crash-safe append-only structured event stream.
- `runs/<runId>/logs/summary.json` — complete per-model and per-attempt report including rejection reasons, compiler stdout/stderr, durations, and token usage.

## Setup & Usage

1. Copy `.env.example` to `.env` and set `GEMINI_API_KEY`:
   ```bash
   cp .env.example .env
   ```
2. Build, typecheck, and run unit tests:
   ```bash
   npm run build
   npm test
   ```
3. Preview config, Lean toolchain, and isolated prompt payload without calling the API:
   ```bash
   npm run dry-run
   ```
4. Execute the full run (both models in order: `gemini-helium` -> `gemini-4-neon`):
   ```bash
   npm start
   ```

### Optional CLI Flags
```bash
npm start -- --specs specs.json --inspect inspect.json --runs-dir runs --lean-bin "lake env lean"
```
