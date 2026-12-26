theorem main_theorem : (∀ (a b c : Nat), a < b → c ≤ a → a - c < b - c) ∧ (∃ a b c : Nat, a < b ∧ ¬(a - c < b - c)) := by
  constructor
  · intro a b c
    have succ_sub_succ_lemma : ∀ (k x : Nat), succ x - succ k = x - k := by
      intro k
      induction k with
      | zero =>
        intro x
        rfl
      | succ k ih =>
        intro x
        change pred (succ x - succ k) = pred (x - k)
        rw [ih]
    intro h_ab h_ca
    induction c generalizing a b with
    | zero =>
      exact h_ab
    | succ c ih =>
      cases a with
      | zero =>
        contradiction
      | succ a' =>
        cases b with
        | zero =>
          contradiction
        | succ b' =>
          have h_ab' : a' < b' := h_ab
          have h_ca' : c ≤ a' := h_ca
          have h_sub := ih a' b' h_ab' h_ca'
          rw [succ_sub_succ_lemma c a', succ_sub_succ_lemma c b']
          exact h_sub
  · use 1, 2, 2
    constructor
    · decide
    · decide
