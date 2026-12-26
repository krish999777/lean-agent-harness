# Manual Specification & Semantic Alignment Audit (`2026-12-24T08-33-12-788Z`)

## Scope & Methodology

Across 50 total runs (25 specs × 2 models), **32 runs** compiled cleanly and passed automated `#print axioms main_theorem` verification (`25/25` for `gemini-4-neon`, `7/25` for `gemini-3.5-flash-lite`).

* **Manual spot-audit coverage:** **6 / 32** compiling files (selected from the highest-risk algorithmic, data-structure, and multi-retry specs).
* **Audit protocol:** Lean 4's kernel and `#print axioms` verify proof soundness given the definitions; manual inspection focused strictly on **definitions (`inductive` / `def`)**, **algorithmic fidelity** (no hidden cheats), **`main_theorem` signature alignment**, and **spec drift across repair rounds** (diffing Attempt 1 vs. the final compiling attempt).
* **Unaudited remainder:** The other **26 / 32** compiling files passed automated compilation and axiom checks (`[propext, Classical.choice, Quot.sound]` only, zero `sorryAx`) but were **not** manually audited line-by-line.

---

## Spot-Audit Summary

| Spec ID | Model | Final Attempt | Axioms | Verdict | Specification / Algorithm Notes |
|---|---|---|---|---|---|
| `DSA-01` | `gemini-4-neon` | Attempt 2 (of 4) | `[propext, Classical.choice, Quot.sound]` | **True Pass** | Real `[lo, hi)` binary search (`mid := lo + (hi - lo) / 2`); no linear-scan cheat. Attempt 1 → 2 changed only the `decreasing_by` tactic block. |
| `DSA-02` | `gemini-4-neon` | Attempt 1 | None | **True Pass** | `IsMinHeap` enforces local parent-to-direct-child ordering via `leRoot` (non-circular); global root minimality is genuinely proved by transitivity. |
| `DSA-04` | `gemini-4-neon` | Attempt 1 | `[propext]` | **True Pass** | `IsBST` constrains all descendants in left/right subtrees via `bstMem`; `bstSearch` genuinely prunes one branch per comparison. |
| `DSA-07` | `gemini-4-neon` | Attempt 1 | None | **True Pass** | `isPalindrome` peels front and back characters using `splitLast` + fuel (`s.length`) without calling `List.reverse` in the implementation. |
| `ALG-05` | `gemini-4-neon` | Attempt 1 | None | **True Pass** | `rleCons` merges adjacent equal runs; `ValidRLE` enforces both `c > 0` and `v ≠ v'` on consecutive pairs. |
| `LOG-02` | `gemini-3.5-flash-lite` | Attempt 4 (of 4) | None | **True Pass** | Zero spec drift across 4 attempts. Failed attempts were purely Lean 4 core syntax / Mathlib tactic leakage (`use`), not specification weakening. |

**Spot-audit result:** `6 / 6` clean passes (**0** semantic alignment failures, **0** implementation cheats, **0** spec mutations across retries).

---

## Detailed File Notes

### `DSA-01` — Binary Search on `Array Nat` (`gemini-4-neon`, Attempt 1 → Attempt 2)
* **Algorithm check:** `binarySearchAux` maintains half-open bounds `lo < hi`, computes `mid := lo + (hi - lo) / 2`, proves `mid < arr.size` via `omega`, and recurses on `(mid + 1, hi)` or `(lo, mid)` with `termination_by hi - lo`. No linear scan or `Array.contains` shortcut.
* **Spec check:** `ArraySorted` and `main_theorem` match `specs.json` verbatim, covering both empty arrays (`arr.size = 0`) and both `↔` directions.
* **Retry diff:** Attempt 1 failed only on two termination subgoals (`⊢ lo + (hi - lo) / 2 - lo < hi - lo`) inside `decreasing_by`. Attempt 2 resolved them by updating the `decreasing_by` tactic (`try simp_wf; omega`) with zero changes to `ArraySorted`, `binarySearch`, or `main_theorem`.

### `DSA-02` — Min-Heap Root Minimality (`gemini-4-neon`, Attempt 1)
* **Spec check:** `IsMinHeap` uses `leRoot` to check only that each node's value is `≤` the values of its direct non-empty children (`left`, `right`) plus recursive `IsMinHeap` on both subtrees. It does not tautologically bake `∀ x, heapMem x h → r ≤ x` into `IsMinHeap`.

### `DSA-04` — BST Search Correctness (`gemini-4-neon`, Attempt 1)
* **Representation check:** `BST.leaf` represents the empty tree (`null`), so `bstMem x BST.leaf := False` and `bstSearch x BST.leaf := false` are exact.
* **Spec & algorithm check:** `IsBST` properly universally quantifies over all descendants (`∀ y, bstMem y left → y < val` and `∀ y, bstMem y right → y > val`), avoiding the classic direct-child BST bug. `bstSearch` descends strictly left on `x < val`, strictly right on `x > val`, and returns `true` on equality.

### `DSA-07` — Palindrome Checker Without `List.reverse` (`gemini-4-neon`, Attempt 1)
* **Constraint check:** `isPalindrome` is implemented via `splitLast` and `isPalindromeFuel s.length s`, peeling head `a` and tail `b` recursively and returning `false` on mismatch. `List.reverse` appears only in helper lemmas and `main_theorem`'s specification, complying with the prompt constraint.

### `ALG-05` — Run-Length Encoding (`gemini-4-neon`, Attempt 1)
* **Anti-cheat check:** `rleEncode` uses `rleCons`, which increments `(v, c + 1)` when `x = v` rather than emitting degenerate `(x, 1)` runs. `ValidRLE` enforces `c > 0`, adjacent distinctness (`v ≠ v'`), and tail validity. `rleDecode` expands each `(v, c)` via `repeatNat`.

### `LOG-02` — Unsorted List Inversion Witness (`gemini-3.5-flash-lite`, Attempt 1 → Attempt 4)
* **Retry diff:** `Sorted` and `main_theorem` remained identical from Attempt 1 through Attempt 4. Attempt 1 failed due to passing an implicit `{xs}` parameter explicitly to `Sorted.cons` and invoking Mathlib's `use` tactic (unavailable in standalone core Lean 4). Attempt 4 fixed both by removing the explicit `ys` argument and replacing `use` with core Lean `exact ⟨...⟩`.

---

## Harness Instrumentation Audit (`sorryAx` False Positives)

The raw `summary.json` reports `total_sorry_rejections: 8` for `gemini-3.5-flash-lite`. Inspecting compiler `stdout` across all 8 rejected attempts reveals **7 false positives**:

| Spec ID | Attempts Flagged | Compiler Exit Code | Root Cause | True `sorry`? |
|---|---|---|---|---|
| `ALG-01` | Attempts 1, 2, 3, 4 | `1` | Syntax errors (`unexpected identifier`) + missing helper identifiers; Lean 4 inserted synthetic `sorryAx` during error recovery | **No** (false positive) |
| `ALG-04` | Attempts 2, 3, 4 | `1` | Invalid `cases` alternative names / type mismatches; Lean 4 inserted synthetic `sorryAx` during error recovery | **No** (false positive) |
| `DSA-06` | Attempt 2 | `1` | Explicit `warning: declaration uses 'sorry'` alongside compile errors | **Yes** (1 genuine `sorry`) |

**Adjusted Flash Lite failure counts:** `84` compile-error rejections (of which `1` also contained an explicit `sorry`), `0` silent `sorry` passes. Because `ALG-01` was misclassified as `rejected_sorry`, the retry prompt did not surface the line-12 syntax error cleanly, causing Flash Lite to repeat the same syntax error across all 4 attempts.
