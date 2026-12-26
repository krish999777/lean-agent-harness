private theorem nat_le_total : ∀ a b : Nat, a ≤ b ∨ b ≤ a
  | 0, _ => Or.inl (Nat.zero_le _)
  | _, 0 => Or.inr (Nat.zero_le _)
  | a + 1, b + 1 =>
    match nat_le_total a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

private theorem nat_le_of_not_le {a b : Nat} (h : ¬ a ≤ b) : b ≤ a :=
  match nat_le_total a b with
  | Or.inl hab => False.elim (h hab)
  | Or.inr hba => hba

private def natMin (a b : Nat) : Nat :=
  if a ≤ b then a else b

private theorem natMin_eq_or (a b : Nat) : natMin a b = a ∨ natMin a b = b :=
  if h : a ≤ b then by
    unfold natMin
    rw [if_pos h]
    exact Or.inl rfl
  else by
    unfold natMin
    rw [if_neg h]
    exact Or.inr rfl

private theorem natMin_le_left (a b : Nat) : natMin a b ≤ a :=
  if h : a ≤ b then by
    unfold natMin
    rw [if_pos h]
    exact Nat.le_refl a
  else by
    unfold natMin
    rw [if_neg h]
    exact nat_le_of_not_le h

private theorem natMin_le_right (a b : Nat) : natMin a b ≤ b :=
  if h : a ≤ b then by
    unfold natMin
    rw [if_pos h]
    exact h
  else by
    unfold natMin
    rw [if_neg h]
    exact Nat.le_refl b

def listMin : List Nat → Option Nat
  | [] => none
  | x :: xs =>
    match listMin xs with
    | none => some x
    | some m => some (natMin x m)

private theorem listMin_cons (a : Nat) (as : List Nat) :
    listMin (a :: as) =
      match listMin as with
      | none => some a
      | some k => some (natMin a k) := rfl

private theorem option_cases {α : Type} (o : Option α) :
    o = none ∨ ∃ x, o = some x :=
  match o with
  | none => Or.inl rfl
  | some x => Or.inr ⟨x, rfl⟩

private theorem mem_cons_elim {α : Type} {x a : α} {as : List α}
    (h : x ∈ a :: as) : x = a ∨ x ∈ as := by
  cases h
  · exact Or.inl rfl
  · apply Or.inr
    assumption

private theorem not_mem_nil {α : Type} {x : α} (h : x ∈ ([] : List α)) : False := by
  cases h

theorem main_theorem :
    ∀ (xs : List Nat),
      (listMin xs = none ↔ xs = []) ∧
      (∀ m, listMin xs = some m → m ∈ xs ∧ ∀ x ∈ xs, m ≤ x) := by
  intro xs
  induction xs with
  | nil =>
    constructor
    · constructor
      · intro _
        rfl
      · intro _
        rfl
    · intro m hm
      cases hm
  | cons a as ih =>
    constructor
    · constructor
      · intro h
        cases option_cases (listMin as) with
        | inl h_as =>
          rw [listMin_cons, h_as] at h
          dsimp at h
          cases h
        | inr h_ex =>
          cases h_ex with
          | intro k h_as =>
            rw [listMin_cons, h_as] at h
            dsimp at h
            cases h
      · intro h
        cases h
    · intro m hm
      cases option_cases (listMin as) with
      | inl h_as =>
        rw [listMin_cons, h_as] at hm
        dsimp at hm
        have hm' : a = m := Option.some.inj hm
        rw [← hm']
        have has : as = [] := ih.1.mp h_as
        rw [has]
        constructor
        · apply List.Mem.head
        · intro x hx
          cases mem_cons_elim hx with
          | inl hxa =>
            rw [hxa]
            exact Nat.le_refl a
          | inr hx' =>
            exact False.elim (not_mem_nil hx')
      | inr h_ex =>
        cases h_ex with
        | intro k h_as =>
          rw [listMin_cons, h_as] at hm
          dsimp at hm
          have hm' : natMin a k = m := Option.some.inj hm
          rw [← hm']
          have hk := ih.2 k h_as
          constructor
          · cases natMin_eq_or a k with
            | inl h =>
              rw [h]
              apply List.Mem.head
            | inr h =>
              rw [h]
              apply List.Mem.tail
              exact hk.1
          · intro x hx
            cases mem_cons_elim hx with
            | inl hxa =>
              rw [hxa]
              exact natMin_le_left a k
            | inr hx' =>
              exact Nat.le_trans (natMin_le_right a k) (hk.2 x hx')
