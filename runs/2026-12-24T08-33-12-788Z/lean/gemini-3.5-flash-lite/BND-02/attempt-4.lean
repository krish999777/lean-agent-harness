def indexOf (x : Nat) (xs : List Nat) : Option Nat :=
  match xs with
  | [] => none
  | y :: ys =>
    if x = y then some 0
    else match indexOf x ys with
      | none => none
      | some i => some (i + 1)

theorem main_theorem (x : Nat) (xs : List Nat) :
    (indexOf x xs = none ↔ x ∉ xs) ∧
    ∀ i, indexOf x xs = some i → ∃ (h : i < xs.length), xs[i] = x ∧ ∀ (j : Nat) (hj : j < i), xs[j] ≠ x := by
  induction xs with
  | nil =>
    constructor
    · simp [indexOf]
    · intro i hi
      simp [indexOf] at hi
  | cons y ys ih =>
    rcases ih with ⟨ih_none, ih_some⟩
    constructor
    · dsimp [indexOf]
      by_cases hxy : x = y
      · subst hxy
        simp
      · simp [hxy]
        cases h_io : indexOf x ys with
        | none =>
          constructor
          · intro _ h_mem
            cases h_mem with
            | head ys_tail => exact hxy rfl
            | tail b h_mem_ys => exact (ih_none.mp h_io) h_mem_ys
          · intro h_notin
            apply ih_none.mpr
            intro h_in
            apply h_notin
            exact List.Mem.tail y h_in
        | some i_ys =>
          constructor
          · intro h_eq
            contradiction
          · intro h_notin
            have h_in_ys : x ∈ ys := by
              by_contra h_not_mem
              have h_none := ih_none.mpr h_not_mem
              rw [h_io] at h_none
              contradiction
            apply h_notin
            exact List.Mem.tail y h_in_ys
    · intro i hi
      dsimp [indexOf] at hi
      by_cases hxy : x = y
      · subst hxy
        simp at hi
        subst hi
        refine ⟨by simp, ?_⟩
        constructor
        · rfl
        · intro j hj
          omega
      · simp [hxy] at hi
        cases h_io : indexOf x ys with
        | none =>
          rw [h_io] at hi
          contradiction
        | some i_ys =>
          rw [h_io] at hi
          injection hi with hi_eq
          subst hi_eq
          rcases ih_some i_ys h_io with ⟨h_len, h_eq_x, h_min⟩
          refine ⟨by simp [h_len], ?_⟩
          constructor
          · dsimp
            exact h_eq_x
          · intro j hj
            cases j with
            | zero =>
              intro h_yx
              dsimp at h_yx
              exact hxy h_yx.symm
            | succ j_ys =>
              dsimp
              apply h_min
              omega
