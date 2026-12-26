private theorem succ_sub_succ (a : Nat) : ∀ b : Nat, (a + 1) - (b + 1) = a - b
  | 0 => rfl
  | b + 1 => congrArg Nat.pred (succ_sub_succ a b)

private theorem le_of_succ_le {a b : Nat} (h : Nat.succ a ≤ b) : a ≤ b := by
  induction h with
  | refl => exact Nat.le.step Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem le_of_succ_le_succ {a b : Nat} : Nat.succ a ≤ Nat.succ b → a ≤ b
  | Nat.le.refl => Nat.le.refl
  | Nat.le.step h => le_of_succ_le h

theorem main_theorem : ∀ (a b : Nat), b ≤ a → (a - b) + b = a
  | _, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | a + 1, b + 1, h =>
    Eq.trans
      (congrArg (fun x => x + (b + 1)) (succ_sub_succ a b))
      (congrArg Nat.succ (main_theorem a b (le_of_succ_le_succ h)))
