theorem filter_length_le (p : Nat → Bool) (xs : List Nat) : (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    dsimp [List.filter]
    cases h_py : p y with
    | true =>
      dsimp [List.length]
      exact Nat.succ_le_succ ih
    | false =>
      dsimp [List.length]
      exact Nat.le_trans ih (Nat.le_succ ys.length)

theorem main_theorem (p : Nat → Bool) (xs : List Nat) (h : ∃ x ∈ xs, p x = false) : (xs.filter p).length < xs.length := by
  induction xs with
  | nil =>
    cases h with
    | intro x hx =>
      cases hx with
      | intro hmem hp =>
        cases hmem
  | cons y ys ih =>
    cases h with
    | intro x hx =>
      cases hx with
      | intro hmem hp =>
        dsimp [List.filter]
        cases h_py : p y with
        | true =>
          dsimp [List.length]
          apply Nat.succ_lt_succ
          apply ih
          cases hmem with
          | head =>
            rw [h_py] at hp
            cases hp
          | tail _ h_tail =>
            exact ⟨x, h_tail, hp⟩
        | false =>
          dsimp [List.length]
          exact Nat.lt_of_le_of_lt (filter_length_le p ys) (Nat.lt_succ_self ys.length)
