theorem main_theorem : (∀ (x : Int), ∃ (y : Int), y < x ∧ x - y = 1) ∧ ¬(∀ (x : Nat), ∃ (y : Nat), y < x ∧ x - y = 1) := by
  constructor
  · intro x
    refine ⟨x - 1, ?_⟩
    constructor
    · omega
    · omega
  · intro h
    have h0 := h 0
    cases h0 with
    | intro y h_conj =>
      cases h_conj with
      | intro _ hy2 =>
        cases y with
        | zero =>
          omega
        | succ n =>
          omega
