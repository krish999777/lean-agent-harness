lemma filter_length_le (p : Nat → Bool) (xs : List Nat) : (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil =>
    rfl
  | cons y ys ih =>
    dsimp [List.filter, List.length]
    match h : p y with
    | true =>
      dsimp
      exact Nat.succ_le_succ ih
    | false =>
      dsimp
      exact Nat.le_trans ih (Nat.le_succ ys.length)

theorem main_theorem (p : Nat → Bool) (xs : List Nat) (h : ∃ x ∈ xs, p x = false) : (xs.filter p).length < xs.length := by
  induction xs generalizing h with
  | nil =>
    cases h with
    | intro x hx =>
      cases hx with
      | intro hmem hp =>
        cases hmem
  | cons y ys ih =>
    dsimp [List.filter, List.length]
    cases h with
    | intro x hx =>
      cases hx with
      | intro hmem hp =>
        cases hmem with
        | head =>
          rw [hp]
          dsimp
          exact Nat.lt_of_le_of_lt (filter_length_le p ys) (Nat.lt_succ_self ys.length)
        | tail _ hmem_ys =>
          match hp_y : p y with
          | true =>
            dsimp [hp_y]
            dsimp [List.length]
            apply Nat.succ_lt_succ
            apply ih
            exact ⟨x, hmem_ys, hp⟩
          | false =>
            dsimp [hp_y]
            exact Nat.lt_of_le_of_lt (filter_length_le p ys) (Nat.lt_succ_self ys.length)
