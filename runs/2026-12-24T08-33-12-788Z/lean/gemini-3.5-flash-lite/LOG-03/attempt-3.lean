theorem main_theorem (f : Nat → Bool) : ∃ (i j : Nat), i < 3 ∧ j < 3 ∧ i ≠ j ∧ f i = f j := by
  cases h0 : f 0 with
  | false =>
    cases h1 : f 1 with
    | false =>
      cases h2 : f 2 with
      | false =>
        exact ⟨0, 1, by decide, by decide, by decide, by rw [h0, h1]⟩
      | true =>
        exact ⟨0, 1, by decide, by decide, by decide, by rw [h0, h1]⟩
    | true =>
      cases h2 : f 2 with
      | false =>
        exact ⟨0, 2, by decide, by decide, by decide, by rw [h0, h2]⟩
      | true =>
        exact ⟨1, 2, by decide, by decide, by decide, by rw [h1, h2]⟩
  | true =>
    cases h1 : f 1 with
    | false =>
      cases h2 : f 2 with
      | false =>
        exact ⟨1, 2, by decide, by decide, by decide, by rw [h1, h2]⟩
      | true =>
        exact ⟨0, 2, by decide, by decide, by decide, by rw [h0, h2]⟩
    | true =>
      cases h2 : f 2 with
      | false =>
        exact ⟨0, 1, by decide, by decide, by decide, by rw [h0, h1]⟩
      | true =>
        exact ⟨0, 1, by decide, by decide, by decide, by rw [h0, h1]⟩
