theorem main_theorem (f : Nat → Bool) : ∃ (i j : Nat), i < 3 ∧ j < 3 ∧ i ≠ j ∧ f i = f j :=
  match f 0, f 1, f 2 with
  | false, false, false => ⟨0, 1, by decide, by decide, by decide, rfl⟩
  | false, false, true => ⟨0, 1, by decide, by decide, by decide, rfl⟩
  | false, true, false => ⟨0, 2, by decide, by decide, by decide, rfl⟩
  | false, true, true => ⟨1, 2, by decide, by decide, by decide, rfl⟩
  | true, false, false => ⟨1, 2, by decide, by decide, by decide, rfl⟩
  | true, false, true => ⟨0, 2, by decide, by decide, by decide, rfl⟩
  | true, true, false => ⟨0, 1, by decide, by decide, by decide, rfl⟩
  | true, true, true => ⟨0, 1, by decide, by decide, by decide, rfl⟩
