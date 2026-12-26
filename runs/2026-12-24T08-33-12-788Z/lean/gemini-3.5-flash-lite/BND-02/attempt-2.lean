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
      contradiction
  | cons y ys ih =>
    constructor
    · dsimp [indexOf]
      by_cases hxy : x = y
      · simp [hxy]
        intro h
        exact h (Or.inl rfl)
      · simp [hxy]
        have ih1 := ih.1
        cases h_io : indexOf x ys with
        | none =>
          simp [h_io]
          constructor
          · intro _ h_mem
            cases h_mem with
            | inl h_eq => exact hxy h_eq
            | inr h_mem_ys =>
              have := ih1.mp h_io
              exact this h_mem_ys
          · intro h_notin
            have h_notin_ys : x ∉ ys := fun h_in => h_notin (Or.inr h_in)
            have := ih1.mpr h_notin_ys
            exact this
        | some i_ys =>
          simp [h_io]
          constructor
          · intro h_eq
            contradiction
          · intro h_notin
            have h_notin_ys : x ∉ ys := by
              intro h_in
              have := ih1.mpr h_in
              rw [h_io] at this
              contradiction
            have := ih1.mpr h_notin_ys
            rw [h_io] at this
            contradiction
    · intro i hi
      dsimp [indexOf] at hi
      by_cases hxy : x = y
      · simp [hxy] at hi
        subst hi
        refine ⟨by simp, ?_⟩
        constructor
        · rfl
        · intro j hj
          contradiction
      · simp [hxy] at hi
        cases h_io : indexOf x ys with
        | none =>
          rw [h_io] at hi
          contradiction
        | some i_ys =>
          rw [h_io] at hi
          cases hi
          have ih2 := ih.2 i_ys h_io
          rcases ih2 with ⟨h_len, h_eq_x, h_min⟩
          refine ⟨by simp [h_len], ?_⟩
          constructor
          · exact h_eq_x
          · intro j hj
            cases j with
            | zero =>
              intro h_yx
              exact hxy h_yx.symm
            | succ j_ys =>
              dsimp
              apply h_min
              omega
