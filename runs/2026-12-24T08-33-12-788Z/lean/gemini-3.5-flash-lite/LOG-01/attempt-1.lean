theorem main_theorem (xs : List Nat) : ∃ (M : Nat), ∀ x ∈ xs, x < M := by
  induction xs with
  | nil =>
    use 0
    intro x h
    cases h
  | cons y ys ih =>
    cases ih with | intro M hM =>
    use y + M + 1
    intro x hx
    cases hx with
    | head _ =>
      omega
    | tail _ h =>
      have := hM x h
      omega
