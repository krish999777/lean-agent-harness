theorem main_theorem :
    (∀ (a b : Nat), b > 0 → (a / b) * b + a % b = a ∧ a % b < b) ∧
    (∃ (a : Nat), ¬(a % 0 < 0)) := by
  constructor
  · intro a b hb
    constructor
    · rw [Nat.mul_comm]
      exact Nat.div_add_mod a b
    · exact Nat.mod_lt a hb
  · refine ⟨0, ?_⟩
    intro h
    cases h
