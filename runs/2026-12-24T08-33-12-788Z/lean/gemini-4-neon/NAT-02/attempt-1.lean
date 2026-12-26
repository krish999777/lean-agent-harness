private theorem succ_sub_succ (a : Nat) : ∀ c : Nat, Nat.succ a - Nat.succ c = a - c
  | 0 => rfl
  | Nat.succ c => congrArg Nat.pred (succ_sub_succ a c)

private theorem pred_le_pred {a b : Nat} (h : Nat.le a b) : Nat.le (Nat.pred a) (Nat.pred b) :=
  Nat.le.rec
    (motive := fun k _ => Nat.le (Nat.pred a) (Nat.pred k))
    Nat.le.refl
    (fun {k} _ =>
      match k with
      | 0 => fun ih => ih
      | Nat.succ _ => fun ih => Nat.le.step ih)
    h

private theorem not_succ_le_zero {n : Nat} (h : Nat.le (Nat.succ n) 0) : False :=
  Nat.le.rec
    (motive := fun k _ => match k with | 0 => False | Nat.succ _ => True)
    True.intro
    (fun _ _ => True.intro)
    h

private theorem sub_lt_sub_right : ∀ (c a b : Nat), a < b → c ≤ a → a - c < b - c
  | 0, _, _, hab, _ => hab
  | Nat.succ c, 0, _, _, hca => False.elim (not_succ_le_zero (n := c) hca)
  | Nat.succ _, Nat.succ a, 0, hab, _ => False.elim (not_succ_le_zero (n := Nat.succ a) hab)
  | Nat.succ c, Nat.succ a, Nat.succ b, hab, hca => by
    rw [succ_sub_succ a c, succ_sub_succ b c]
    exact sub_lt_sub_right c a b
      (pred_le_pred (a := Nat.succ (Nat.succ a)) (b := Nat.succ b) hab)
      (pred_le_pred (a := Nat.succ c) (b := Nat.succ a) hca)

theorem main_theorem :
    (∀ (a b c : Nat), a < b → c ≤ a → a - c < b - c) ∧
    (∃ (a b c : Nat), a < b ∧ ¬(a - c < b - c)) :=
  ⟨fun a b c hab hca => sub_lt_sub_right c a b hab hca,
   ⟨0, 1, 1, (Nat.le.refl : Nat.le (Nat.succ 0) (Nat.succ 0)),
    fun h => not_succ_le_zero (n := 0) h⟩⟩
