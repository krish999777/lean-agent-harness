def listMin : List Nat → Option Nat
  | [] => none
  | x :: xs => match listMin xs with
    | none => some x
    | some m => some (if x ≤ m then x else m)

theorem listMin_none_iff (xs : List Nat) : listMin xs = none ↔ xs = [] := by
  induction xs with
  | nil =>
    simp [listMin]
  | cons x xs ih =>
    constructor
    · intro h
      dsimp [listMin] at h
      generalize h_rec : listMin xs = opt at h
      cases opt with
      | none =>
        dsimp at h
        contradiction
      | some m =>
        dsimp at h
        split at h <;> contradiction
    · intro h
      contradiction

theorem main_theorem (xs : List Nat) :
    (listMin xs = none ↔ xs = []) ∧ (∀ m, listMin xs = some m → m ∈ xs ∧ ∀ x ∈ xs, m ≤ x) := by
  constructor
  · exact listMin_none_iff xs
  · intro m' h
    induction xs generalizing m' with
    | nil =>
      dsimp [listMin] at h
      contradiction
    | cons x xs ih =>
      dsimp [listMin] at h
      generalize h_rec : listMin xs = optM at h
      cases optM with
      | none =>
        dsimp at h
        injection h with h_eq
        subst h_eq
        constructor
        · exact List.Mem.head xs
        · intro y hy
          cases hy with
          | head => exact Nat.le_refl x
          | tail _ h_in =>
            have h_xs : xs = [] := (listMin_none_iff xs).mp h_rec
            subst h_xs
            cases h_in
      | some m =>
        dsimp at h
        split at h
        · next h_le =>
          injection h with h_eq
          subst h_eq
          have h_spec := ih m h_rec
          constructor
          · exact List.Mem.head xs
          · intro y hy
            cases hy with
            | head => exact h_le
            | tail _ h_in =>
              have h_m_le_y := h_spec.2 y h_in
              exact Nat.le_trans h_le h_m_le_y
        · next h_le =>
          injection h with h_eq
          subst h_eq
          have h_spec := ih m h_rec
          constructor
          · exact List.Mem.tail x h_spec.1
          · intro y hy
            cases hy with
            | head =>
              omega
            | tail _ h_in =>
              exact h_spec.2 y h_in
