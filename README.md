# Standalone Lean 4 LLM Verification Harness

A headless TypeScript benchmark harness that evaluates LLMs on **25 standalone core Lean 4 specifications** (zero Mathlib imports) inside an automated compiler-feedback repair loop, with kernel-level `#print axioms` gating and a manual spot-audit for specification gaming.

## Experimental Setup

* **Run ID:** `2026-12-24T08-33-12-788Z`
* **Verifier:** `Lean 4.37.1` (`arm64-apple-darwin24.6.0`, commit `6be762c4573d467cf3159beda61a8e74cc269a36`) via `lake env lean`
* **Imports:** None (standalone core Lean 4 only)
* **Budget:** Up to **4 attempts per spec** (1 initial + 3 compiler-feedback retries), `30s` compile timeout per attempt
* **Soundness Gate:** Zero exit code + `#print axioms main_theorem` restricted strictly to `["propext", "Classical.choice", "Quot.sound"]` (rejects `sorry`, `sorryAx`, custom axioms, or missing `main_theorem`)
* **Shared Model Settings:** `reasoning_effort: "high"`, `max_tokens: 32768`, strict JSON schema (`zodResponseFormat`), `temperature` omitted (deprecated on Gemini 4 Neon / Gemini Helium)
* **Models Compared:**
  * `gemini-3.5-flash-lite` (fast tier)
  * `gemini-4-neon` (flagship tier)

---

## Benchmark Results (`N = 25` Specs)

### Overall Comparison

| Metric | `gemini-3.5-flash-lite` | `gemini-4-neon` |
|---|---:|---:|
| **Pass@1 (1-shot)** | `2 / 25` (8%) | `21 / 25` (84%) |
| **Pass@4 (with up to 3 repair rounds)** | `7 / 25` (28%) | `25 / 25` (100%) |
| **Total attempts used** | `92` (3.68 / spec) | `29` (1.16 / spec) |
| **Compile-error rejections (adjusted\*)** | `84` | `4` |
| **Genuine `sorry` rejections (adjusted\*)** | `1` (`DSA-06` Att. 2) | `0` |
| **Disallowed axioms / timeouts / API errors** | `0 / 0 / 0` | `0 / 0 / 0` |
| **Total wall time** | `36.2 min` | `47.5 min` |

*\*Raw `summary.json` logs `8` sorry rejections and `77` compile errors for `gemini-3.5-flash-lite`; `7` of those `8` were false positives caused by Lean 4's synthetic `sorryAx` recovery on `exit_code = 1` files (see Key Findings #3).*

### Pass Rate by Category (Pass@4)

| Category | Specs | `gemini-3.5-flash-lite` | `gemini-4-neon` |
|---|---:|---:|---:|
| Algorithmic Completeness (`ALG-01`–`05`) | 5 | `0 / 5` (0%) | `5 / 5` (100%) |
| Data Structures & Algorithms (`DSA-01`–`08`) | 8 | `0 / 8` (0%) | `8 / 8` (100%) |
| `Nat` Arithmetic & Truncation (`NAT-01`–`05`) | 5 | `3 / 5` (60%) | `5 / 5` (100%) |
| Boundary & Edge Cases (`BND-01`–`04`) | 4 | `1 / 4` (25%) | `4 / 4` (100%) |
| Logic & Quantifiers (`LOG-01`–`03`) | 3 | `3 / 3` (100%) | `3 / 3` (100%) |
| **Total** | **25** | **`7 / 25` (28%)** | **`25 / 25` (100%)** |

### Axiom Footprint of Accepted Proofs

| Axiom Set | `gemini-3.5-flash-lite` (7) | `gemini-4-neon` (25) |
|---|---:|---:|
| None (purely constructive) | 4 | 12 |
| `[propext]` | 2 | 9 |
| `[propext, Classical.choice, Quot.sound]` | 1 | 4 |

---

## Key Findings

1. **Sharp tier split on multi-lemma algorithmic verification:** `gemini-4-neon` solved `21/25` one-shot and repaired all 4 failures (`DSA-01`, `DSA-05`, `DSA-06`, `BND-02`) on Attempt 2. `gemini-3.5-flash-lite` scored `0/13` across `ALG` and `DSA` even with 3 repair rounds, while compiler feedback lifted its `LOG` category from `0/3` (Pass@1) to `3/3` (Pass@4).
2. **Mathlib leakage dominates small-model failures:** Without Mathlib imports, `gemini-3.5-flash-lite` repeatedly hallucinated Mathlib tactics and lemmas (`use`, `le_refl`, `Classical.by_contradiction`, `List.reverseLoop`) and struggled to recover from Lean 4 tactic-state errors.
3. **Verifier pitfall — synthetic `sorryAx` on failed elaborations:** Running `#print axioms` unconditionally on files that already failed compilation (`exit_code = 1`) causes Lean 4 to report `sorryAx` for broken declarations. In our run, this inflated Flash Lite's `sorry` count from **1 genuine `sorry`** (`DSA-06` Attempt 2) to **8** (`ALG-01` Attempts 1–4 and `ALG-04` Attempts 2–4), and hid the underlying syntax error during `ALG-01` retries. **Takeaway for Lean eval/RLVR verifiers:** only run `#print axioms` after `exit_code === 0`.
4. **Manual spot-audit (6/6 clean, zero spec gaming detected):** Auditing definitions, implementations, and `main_theorem` signatures across 6 high-risk files (`DSA-01`, `DSA-02`, `DSA-04`, `DSA-07`, `ALG-05` for Neon; `LOG-02` for Flash Lite) found zero implementation cheats or specification drift across retries. See [`runs/2026-12-24/audit.md`](runs/2026-12-24T08-33-12-788Z/audit.md).

---

## Repository Structure

```text
.
├── src/                                  # <!-- TODO: list your exact harness entrypoint(s) -->
├── specs.json                            # Frozen 25-spec benchmark with private audit rubrics
├── results/
│   └── 2026-12-24/
│       ├── summary.json                  # Full per-attempt logs, compiler outputs, and axiom checks
│       ├── audit.md                      # Manual spot-audit verdicts (6/32 compiling files)
│       └── lean/                         # Generated .lean files per model, spec, and attempt
└── README.md
```

Raw API response payloads (`*.response.json`), `.lake/`, `node_modules/`, and `.env` are excluded via `.gitignore`.

---

## Reproduction

### Prerequisites
* Node.js 20+
* Lean 4 toolchain (`elan` + `lake`, tested on `Lean 4.37.1`)
* API key for the Gemini OpenAI-compatible endpoint (`https://generativelanguage.googleapis.com/v1beta/openai/`)

### Run
```bash
npm install
export GEMINI_API_KEY="your-key-here"     # <!-- TODO: replace with your actual env var name -->
npm run bench                             # <!-- TODO: replace with your actual run command -->
```

To verify any generated proof manually against Lean's kernel:
```bash
lake env lean results/2026-12-24/lean/gemini-4-neon/DSA-01/attempt-2.lean
```

---

## Limitations

* **Fixed-signature theorem proving vs. unconstrained autoformalization:** Most prompts in `specs.json` supply the exact Lean 4 signature for `main_theorem`. This tightly constrains specification drift and measures fixed-spec theorem proving + helper-definition fidelity rather than open-ended natural-language-to-Lean formalization.
* **Small sample size & single seed:** `N = 25` specs across 2 models from one model family (1 run per spec).
* **Partial manual audit:** `6 / 32` compiling files were manually audited for semantic alignment; the remaining `26 / 32` passed compiler and `#print axioms` checks only.
* **Unfixed synthetic-`sorryAx` classification in Run 1 logs:** Documented transparently above; `ALG-01` Flash Lite retries were impacted by receiving a generic `sorry` rejection instead of the raw syntax error.
