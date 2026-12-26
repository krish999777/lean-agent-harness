theorem main_theorem : (∀ (a b c : Nat), a < b → c ≤ a → a - c < b - c) ∧ (∃ a b c : Nat, a < b ∧ ¬(a - c < b - c)) := by
  constructor
  · intro a b c h_ab h_ca
    induction c generalizing a b with
    | zero =>
      exact h_ab
    | succ c ih =>
      cases a with
      | zero =>
        cases h_ca
      | succ a' =>
        cases b with
        | zero =>
          cases h_ab
        | succ b' =>
          exact ih a' b' h_ab h_ca
  · use 1, 2, 2
    constructor
    · exact Nat.le.refl 2
    · intro h
      cases h
