theorem main_theorem : ∀ (f : Nat → Bool), ∃ (i j : Nat), i < 3 ∧ j < 3 ∧ i ≠ j ∧ f i = f j :=
  fun f =>
    match h0 : f 0, h1 : f 1, h2 : f 2 with
    | false, false, _ => ⟨0, 1, by decide, by decide, by decide, h0.trans h1.symm⟩
    | true, true, _ => ⟨0, 1, by decide, by decide, by decide, h0.trans h1.symm⟩
    | false, true, false => ⟨0, 2, by decide, by decide, by decide, h0.trans h2.symm⟩
    | true, false, true => ⟨0, 2, by decide, by decide, by decide, h0.trans h2.symm⟩
    | false, true, true => ⟨1, 2, by decide, by decide, by decide, h1.trans h2.symm⟩
    | true, false, false => ⟨1, 2, by decide, by decide, by decide, h1.trans h2.symm⟩
