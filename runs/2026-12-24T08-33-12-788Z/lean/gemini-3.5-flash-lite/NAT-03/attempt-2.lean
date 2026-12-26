theorem main_theorem : (∀ (a b : Nat), b > 0 → (a / b) * b + a % b = a ∧ a % b < b) ∧ (∃ (a : Nat), ¬(a % 0 < 0)) := by
  constructor
  · intro a b hb
    constructor
    · have h := Nat.div_add_mod a b
      rw [Nat.mul_comm] at h
      exact h
    · exact Nat.mod_lt a hb
  · use 0
    intro h
    cases h
