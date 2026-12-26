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
    constructor
    · dsimp [indexOf]
      by_cases hxy : x = y
      · subst hxy
        simp
        intro h
        exact h (Or.inl rfl)
      · dsimp
        have ih1 := ih.1
        cases h_io : indexOf x ys with
        | none =>
          simp
          constructor
          · intro _ h_mem
            cases h_mem with
            | inl h1 => exact hxy h1.symm
            | inr h2 =>
              have h_not_mem := ih1.mp h_io
              exact h_not_mem h2
          · intro h_notin
            have h_notin_ys : x ∉ ys := fun h_mem => h_notin (Or.inr h_mem)
            exact ih1.mpr h_notin_ys
        | some i_ys =>
          simp
          constructor
          · intro h_eq
            contradiction
          · intro h_mem
            have h_in_ys : x ∈ ys := by
              cases h_mem with
              | inl h1 =>
                exfalso
                exact hxy h1.symm
              | inr h2 => exact h2
            have ih_some := ih1.mpr h_in_ys
            rw [h_io] at ih_some
            contradiction
    · intro i hi
      dsimp [indexOf] at hi
      by_cases hxy : x = y
      · subst hxy
        simp [hxy] at hi
        subst hi
        refine ⟨by omega, ?_⟩
        constructor
        · rfl
        · intro j hj
          omega
      · simp [hxy] at hi
        cases h_io : indexOf x ys with
        | none =>
          rw [h_io] at hi
          simp at hi
        | some i_ys =>
          rw [h_io] at hi
          injection hi with hi_eq
          subst hi_eq
          have ih2 := ih.2 i_ys h_io
          let ⟨h_len, h_eq_x, h_min⟩ := ih2
          refine ⟨by omega, ?_⟩
          constructor
          · exact h_eq_x
          · intro j hj
            cases j with
            | zero =>
              simp
              exact hxy.symm
            | succ j_ys =>
              dsimp
              apply h_min
              omega
