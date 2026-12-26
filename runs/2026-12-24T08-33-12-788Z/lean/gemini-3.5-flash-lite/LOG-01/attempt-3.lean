theorem lt_add_one_of_le (a b : Nat) : a < a + b + 1 := by
  induction b with
  | zero =>
    exact Nat.lt_succ_self a
  | succ b ih =>
    have h_eq : a + Nat.succ b + 1 = Nat.succ (a + b + 1) := rfl
    rw [h_eq]
    exact Nat.lt_trans ih (Nat.lt_succ_self (a + b + 1))

theorem main_theorem (xs : List Nat) : ∃ (M : Nat), ∀ x ∈ xs, x < M := by
  induction xs with
  | nil =>
    exists 0
    intro x h
    cases h
  | cons y ys ih =>
    cases ih with
    | intro M hM =>
      exists y + M + 1
      intro x hx
      cases hx with
      | head _ =>
        exact lt_add_one_of_le y M
      | tail _ h =>
        have h1 := hM x h
        have h_M_bound : M < y + M + 1 := by
          have h_lt := lt_add_one_of_le M y
          rw [Nat.add_comm M y] at h_lt
          exact h_lt
        exact Nat.lt_trans h1 h_M_bound
