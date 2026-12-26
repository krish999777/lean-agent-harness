theorem main_theorem (xs : List Nat) : ∃ (M : Nat), ∀ x ∈ xs, x < M := by
  induction xs with
  | nil =>
    exact ⟨0, by intro x h; cases h⟩
  | cons y ys ih =>
    cases ih with
    | intro M hM =>
      refine ⟨y + M + 1, ?_⟩
      intro x hx
      cases hx with
      | head _ =>
        have h1 : y ≤ y + M := Nat.le_add_right y M
        exact Nat.lt_of_le_of_lt h1 (Nat.lt_succ_self (y + M))
      | tail _ h =>
        have h1 := hM x h
        have h2 : M ≤ M + y := Nat.le_add_right M y
        have h3 : M + y = y + M := Nat.add_comm M y
        have h4 : M ≤ y + M := by
          rw [h3] at h2
          exact h2
        have h5 := Nat.lt_of_le_of_lt h4 (Nat.lt_succ_self (y + M))
        exact Nat.lt_trans h1 h5
