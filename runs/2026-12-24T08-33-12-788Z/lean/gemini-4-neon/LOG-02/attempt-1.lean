inductive Sorted : List Nat → Prop where
  | nil : Sorted []
  | single (x : Nat) : Sorted [x]
  | cons {a b : Nat} {xs : List Nat} : a ≤ b → Sorted (b :: xs) → Sorted (a :: b :: xs)

private theorem zero_le : ∀ (n : Nat), Nat.le 0 n
  | 0 => Nat.le.refl
  | Nat.succ n => Nat.le.step (zero_le n)

private theorem succ_le_succ : ∀ {m n : Nat}, Nat.le m n → Nat.le (Nat.succ m) (Nat.succ n)
  | _, _, Nat.le.refl => Nat.le.refl
  | _, _, Nat.le.step h => Nat.le.step (succ_le_succ h)

private theorem le_or_lt : ∀ (a b : Nat), a ≤ b ∨ b < a
  | 0, b => Or.inl (zero_le b)
  | Nat.succ a, 0 => Or.inr (succ_le_succ (zero_le a))
  | Nat.succ a, Nat.succ b =>
    match le_or_lt a b with
    | Or.inl h => Or.inl (succ_le_succ h)
    | Or.inr h => Or.inr (succ_le_succ h)

theorem main_theorem : ∀ (xs : List Nat), ¬Sorted xs →
    ∃ (pre suf : List Nat) (a b : Nat), xs = pre ++ a :: b :: suf ∧ b < a := by
  intro xs
  induction xs with
  | nil =>
    intro h
    exact False.elim (h Sorted.nil)
  | cons a tl ih =>
    cases tl with
    | nil =>
      intro h
      exact False.elim (h (Sorted.single a))
    | cons b rest =>
      intro h
      cases le_or_lt a b with
      | inl hab =>
        have hnot : ¬Sorted (b :: rest) := fun hs => h (Sorted.cons hab hs)
        exact match ih hnot with
          | ⟨pre, suf, x, y, heq, hlt⟩ =>
            ⟨a :: pre, suf, x, y, congrArg (List.cons a) heq, hlt⟩
      | inr hba =>
        exact ⟨[], rest, a, b, rfl, hba⟩
