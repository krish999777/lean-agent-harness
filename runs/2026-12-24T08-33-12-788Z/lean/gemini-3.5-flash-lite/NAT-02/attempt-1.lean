theorem main_theorem : (∀ (a b c : Nat), a < b → c ≤ a → a - c < b - c) ∧ (∃ a b c : Nat, a < b ∧ ¬(a - c < b - c)) := by
  constructor
  · intro a b c h_lt h_le
    omega
  · use 1, 2, 2
    constructor
    · exact Nat.lt_succ_self 1
    · intro h
      omega
