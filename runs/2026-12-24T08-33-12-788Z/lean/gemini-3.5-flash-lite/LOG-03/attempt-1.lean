theorem main_theorem (f : Nat → Bool) : ∃ (i j : Nat), i < 3 ∧ j < 3 ∧ i ≠ j ∧ f i = f j := by
  cases h0 : f 0 with
  | false =>
    cases h1 : f 1 with
    | false =>
      cases h2 : f 2 with
      | false =>
        use 0, 1
        refine ⟨by decide, by decide, by decide, ?_⟩
        rw [h0, h1]; rfl
      | true =>
        use 0, 1
        refine ⟨by decide, by decide, by decide, ?_⟩
        rw [h0, h1]; rfl
    | true =>
      cases h2 : f 2 with
      | false =>
        use 0, 2
        refine ⟨by decide, by decide, by decide, ?_⟩
        rw [h0, h2]; rfl
      | true =>
        use 1, 2
        refine ⟨by decide, by decide, by decide, ?_⟩
        rw [h1, h2]; rfl
  | true =>
    cases h1 : f 1 with
    | false =>
      cases h2 : f 2 with
      | false =>
        use 1, 2
        refine ⟨by decide, by decide, by decide, ?_⟩
        rw [h1, h2]; rfl
      | true =>
        use 0, 2
        refine ⟨by decide, by decide, by decide, ?_⟩
        rw [h0, h2]; rfl
    | true =>
      cases h2 : f 2 with
      | false =>
        use 0, 1
        refine ⟨by decide, by decide, by decide, ?_⟩
        rw [h0, h1]; rfl
      | true =>
        use 0, 1
        refine ⟨by decide, by decide, by decide, ?_⟩
        rw [h0, h1]; rfl
