inductive BST where
  | leaf : BST
  | node (val : Nat) (left right : BST) : BST

def bstMem (x : Nat) : BST → Prop
  | BST.leaf => False
  | BST.node val left right => x = val ∨ bstMem x left ∨ bstMem x right
  
def IsBST : BST → Prop
  | BST.leaf => True
  | BST.node val left right =>
    (∀ y, bstMem y left → y < val) ∧
    (∀ y, bstMem y right → y > val) ∧
    IsBST left ∧
    IsBST right

def bstSearch (x : Nat) : BST → Bool
  | BST.leaf => false
  | BST.node val left right =>
    if x < val then
      bstSearch x left
    else if x > val then
      bstSearch x right
    else
      true

private theorem nat_le_of_succ_le {a b : Nat} (h : Nat.le (a + 1) b) : Nat.le a b := by
  induction h with
  | refl => exact Nat.le.step Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem nat_le_of_succ_le_succ {a b : Nat} (h : Nat.le (a + 1) (b + 1)) : Nat.le a b := by
  cases h with
  | refl => exact Nat.le.refl
  | step h' => exact nat_le_of_succ_le h'

private theorem nat_succ_le_succ {a b : Nat} (h : Nat.le a b) : Nat.le (a + 1) (b + 1) := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem nat_zero_le : ∀ b : Nat, Nat.le 0 b
  | 0 => Nat.le.refl
  | b + 1 => Nat.le.step (nat_zero_le b)

private theorem nat_succ_lt_succ {a b : Nat} (h : a < b) : a + 1 < b + 1 :=
  nat_succ_le_succ (a := a + 1) (b := b) h

private theorem nat_lt_of_succ_lt_succ {a b : Nat} (h : a + 1 < b + 1) : a < b :=
  nat_le_of_succ_le_succ (a := a + 1) (b := b) h

private theorem nat_zero_lt_succ (b : Nat) : 0 < b + 1 :=
  nat_succ_le_succ (nat_zero_le b)

private theorem nat_not_lt_zero (n : Nat) (h : n < 0) : False := by
  have h' : Nat.le (n + 1) 0 := h
  cases h'

private theorem nat_lt_irrefl : ∀ n : Nat, ¬ (n < n)
  | 0, h => nat_not_lt_zero 0 h
  | n + 1, h => nat_lt_irrefl n (nat_lt_of_succ_lt_succ h)

private theorem nat_lt_asymm : ∀ (a b : Nat), a < b → ¬ (b < a)
  | 0, _, _, h2 => nat_not_lt_zero _ h2
  | _, 0, h1, _ => nat_not_lt_zero _ h1
  | a + 1, b + 1, h1, h2 =>
    nat_lt_asymm a b (nat_lt_of_succ_lt_succ h1) (nat_lt_of_succ_lt_succ h2)

private theorem nat_eq_of_not_lt_of_not_gt : ∀ (a b : Nat), ¬ (a < b) → ¬ (b < a) → a = b
  | 0, 0, _, _ => rfl
  | 0, b + 1, h1, _ => False.elim (h1 (nat_zero_lt_succ b))
  | a + 1, 0, _, h2 => False.elim (h2 (nat_zero_lt_succ a))
  | a + 1, b + 1, h1, h2 =>
    congrArg Nat.succ (nat_eq_of_not_lt_of_not_gt a b
      (fun h => h1 (nat_succ_lt_succ h))
      (fun h => h2 (nat_succ_lt_succ h)))

theorem main_theorem : ∀ (x : Nat) (t : BST), IsBST t → (bstSearch x t = true ↔ bstMem x t) := by
  intro x t
  induction t with
  | leaf =>
    intro _
    simp only [bstSearch, bstMem]
    constructor
    · intro h
      cases h
    · intro h
      exact False.elim h
  | node val left right ihL ihR =>
    intro hbst
    dsimp only [IsBST] at hbst
    have hL : ∀ y, bstMem y left → y < val := hbst.1
    have hR : ∀ y, bstMem y right → y > val := hbst.2.1
    have hIsL : IsBST left := hbst.2.2.1
    have hIsR : IsBST right := hbst.2.2.2
    simp only [bstSearch, bstMem]
    cases (inferInstance : Decidable (x < val)) with
    | isTrue h1 =>
      rw [if_pos h1]
      constructor
      · intro hs
        exact Or.inr (Or.inl ((ihL hIsL).mp hs))
      · intro hm
        cases hm with
        | inl heq =>
          rw [heq] at h1
          exact False.elim (nat_lt_irrefl val h1)
        | inr hm' =>
          cases hm' with
          | inl hml => exact (ihL hIsL).mpr hml
          | inr hmr => exact False.elim (nat_lt_asymm x val h1 (hR x hmr))
    | isFalse h1 =>
      rw [if_neg h1]
      cases (inferInstance : Decidable (x > val)) with
      | isTrue h2 =>
        rw [if_pos h2]
        constructor
        · intro hs
          exact Or.inr (Or.inr ((ihR hIsR).mp hs))
        · intro hm
          cases hm with
          | inl heq =>
            rw [heq] at h2
            exact False.elim (nat_lt_irrefl val h2)
          | inr hm' =>
            cases hm' with
            | inl hml => exact False.elim (h1 (hL x hml))
            | inr hmr => exact (ihR hIsR).mpr hmr
      | isFalse h2 =>
        rw [if_neg h2]
        constructor
        · intro _
          exact Or.inl (nat_eq_of_not_lt_of_not_gt x val h1 h2)
        · intro _
          rfl
