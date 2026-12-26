private theorem nat_zero_sub : ∀ n : Nat, 0 - n = 0
  | 0 => rfl
  | n + 1 => congrArg Nat.pred (nat_zero_sub n)

private theorem nat_succ_sub_succ (m : Nat) : ∀ n : Nat, (m + 1) - (n + 1) = m - n
  | 0 => rfl
  | n + 1 => congrArg Nat.pred (nat_succ_sub_succ m n)

private theorem nat_le_of_succ_le {a b : Nat} (h : a + 1 ≤ b) : a ≤ b := by
  change Nat.le (Nat.succ a) b at h
  induction h with
  | refl => exact Nat.le.step Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem nat_le_of_succ_le_succ {a b : Nat} (h : a + 1 ≤ b + 1) : a ≤ b := by
  change Nat.le (Nat.succ a) (Nat.succ b) at h
  cases h with
  | refl => exact Nat.le.refl
  | step h' => exact nat_le_of_succ_le h'

private theorem nat_not_succ_le_zero {a : Nat} (h : a + 1 ≤ 0) : False := by
  change Nat.le (Nat.succ a) Nat.zero at h
  cases h

private theorem nat_not_lt_zero {a : Nat} (h : a < 0) : False :=
  nat_not_succ_le_zero h

private theorem nat_lt_of_succ_lt_succ {a b : Nat} (h : a + 1 < b + 1) : a < b :=
  nat_le_of_succ_le_succ h

private theorem take_append_drop : ∀ (xs : List Nat) (n : Nat), xs.take n ++ xs.drop n = xs
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | x :: xs, n + 1 => congrArg (List.cons x) (take_append_drop xs n)

private theorem length_drop : ∀ (xs : List Nat) (n : Nat), (xs.drop n).length = xs.length - n
  | [], 0 => rfl
  | [], n + 1 => (nat_zero_sub (n + 1)).symm
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => (length_drop xs n).trans (nat_succ_sub_succ xs.length n).symm

private theorem length_take_of_le :
    ∀ (xs : List Nat) (n : Nat), n ≤ xs.length → (xs.take n).length = n
  | [], 0, _ => rfl
  | [], _ + 1, h => False.elim (nat_not_succ_le_zero h)
  | _ :: _, 0, _ => rfl
  | _ :: xs, n + 1, h =>
    congrArg Nat.succ (length_take_of_le xs n (nat_le_of_succ_le_succ h))

private theorem length_take_of_lt :
    ∀ (xs : List Nat) (n : Nat), xs.length < n → (xs.take n).length = xs.length
  | [], 0, h => False.elim (nat_not_lt_zero h)
  | [], _ + 1, _ => rfl
  | _ :: _, 0, h => False.elim (nat_not_lt_zero h)
  | _ :: xs, n + 1, h =>
    congrArg Nat.succ (length_take_of_lt xs n (nat_lt_of_succ_lt_succ h))

theorem main_theorem :
    ∀ (xs : List Nat) (n : Nat),
      xs.take n ++ xs.drop n = xs ∧
      (xs.drop n).length = xs.length - n ∧
      (n ≤ xs.length → (xs.take n).length = n) ∧
      (xs.length < n → (xs.take n).length = xs.length) :=
  fun xs n =>
    ⟨take_append_drop xs n,
     length_drop xs n,
     length_take_of_le xs n,
     length_take_of_lt xs n⟩
