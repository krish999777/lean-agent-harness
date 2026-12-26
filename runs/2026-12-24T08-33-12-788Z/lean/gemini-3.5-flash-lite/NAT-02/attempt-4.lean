open Nat

lemma le_of_succ_le {x y : Nat} (h : succ x ≤ y) : x ≤ y := by
  induction h with
  | refl => exact Nat.le.step (Nat.le.refl x)
  | step h_prev ih => exact Nat.le.step ih

lemma le_of_succ_le_succ {n m : Nat} (h : succ n ≤ succ m) : n ≤ m := by
  cases h with
  | refl => exact Nat.le.refl n
  | step h_prev => exact le_of_succ_le h_prev

lemma succ_sub_succ (x y : Nat) : succ x - succ y = x - y := by
  induction y generalizing x with
  | zero => rfl
  | succ y' ih =>
    change pred (succ x - succ y') = pred (x - y')
    rw [ih x]

theorem main_theorem : (∀ (a b c : Nat), a < b → c ≤ a → a - c < b - c) ∧ (∃ a b c : Nat, a < b ∧ ¬(a - c < b - c)) := by
  constructor
  · intro a b c h_ab h_ca
    induction c generalizing a b with
    | zero =>
      exact h_ab
    | succ c' ih =>
      cases a with
      | zero =>
        cases h_ca
      | succ a' =>
        cases b with
        | zero =>
          cases h_ab
        | succ b' =>
          have h_ab' : a' < b' := le_of_succ_le_succ h_ab
          have h_ca' : c' ≤ a' := le_of_succ_le_succ h_ca
          have h_sub := ih a' b' h_ab' h_ca'
          rw [succ_sub_succ a' c', succ_sub_succ b' c']
          exact h_sub
  · use 1, 2, 2
    constructor
    · exact Nat.le.refl 2
    · intro h
      cases h
