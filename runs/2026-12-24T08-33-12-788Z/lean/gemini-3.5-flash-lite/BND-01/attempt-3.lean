def listMin : List Nat → Option Nat
  | [] => none
  | x :: xs => match listMin xs with
    | none => some x
    | some m => some (if x ≤ m then x else m)

theorem listMin_none (xs : List Nat) : listMin xs = none ↔ xs = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp [listMin]
    cases h : listMin xs <;> simp [h]

theorem listMin_some_mem_and_le (xs : List Nat) (m : Nat) (h : listMin xs = some m) :
    m ∈ xs ∧ ∀ x ∈ xs, m ≤ x := by
  induction xs generalizing m with
  | nil =>
    dsimp [listMin] at h
    contradiction
  | cons x xs ih =>
    dsimp [listMin] at h
    cases h_sub : listMin xs with
    | none =>
      dsimp [h_sub] at h
      injection h with h_eq
      subst h_eq
      constructor
      · exact List.Mem.head xs
      · intro y hy
        cases hy with
        | head => exact Nat.le_refl x
        | tail _ h_in =>
          have : xs = [] := (listMin_none xs).mp h_sub
          subst this
          cases h_in
    | some m' =>
      dsimp [h_sub] at h
      split at h
      · next h_le =>
        injection h with h_eq
        subst h_eq
        have h_spec := ih m' h_sub
        constructor
        · exact List.Mem.head xs
        · intro y hy
          cases hy with
          | head => exact h_le
          | tail _ h_in =>
            have := h_spec.2 y h_in
            exact Nat.le_trans h_le this
      · next h_le =>
        injection h with h_eq
        subst h_eq
        have h_spec := ih m' h_sub
        constructor
        · exact List.Mem.tail x h_spec.1
        · intro y hy
          cases hy with
          | head => omega
          | tail _ h_in =>
            exact h_spec.2 y h_in

theorem main_theorem (xs : List Nat) :
    (listMin xs = none ↔ xs = []) ∧ (∀ m, listMin xs = some m → m ∈ xs ∧ ∀ x ∈ xs, m ≤ x) := by
  constructor
  · exact listMin_none xs
  · intro m h
    exact listMin_some_mem_and_le xs m h
