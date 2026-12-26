theorem main_theorem : (∀ (a b : Nat), b > 0 → (a / b) * b + a % b = a ∧ a % b < b) ∧ (∃ (a : Nat), ¬(a % 0 < 0)) := ⟨fun a b hb => ⟨Nat.div_add_mod a b, Nat.mod_lt a hb⟩, ⟨0, fun h => by cases h⟩⟩
