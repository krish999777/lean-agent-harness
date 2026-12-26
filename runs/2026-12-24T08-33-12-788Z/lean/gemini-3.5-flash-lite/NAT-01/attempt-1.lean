theorem main_theorem : ∀ (a b : Nat), b ≤ a → (a - b) + b = a := fun a b h => Nat.sub_add_cancel h
