lemma succ_sub_succ (a b : Nat) : (a + 1) - (b + 1) = a - b := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    change Nat.pred ((a + 1) - (b + 1)) = Nat.pred (a - b)
    rw [ih a]

theorem main_theorem (xs : List Nat) (n : Nat) :
    xs.take n ++ xs.drop n = xs ∧
    (xs.drop n).length = xs.length - n ∧
    (n ≤ xs.length → (xs.take n).length = n) ∧
    (xs.length < n → (xs.take n).length = xs.length) := by
  induction n generalizing xs with
  | zero =>
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp
    · intro _
      rfl
    · intro h
      cases h
  | succ n ih =>
    cases xs with
    | nil =>
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rfl
      · intro h
        cases h
      · intro _
        rfl
    | cons x xs' =>
      rcases ih xs' with ⟨h1, h2, h3, h4⟩
      refine ⟨by simp [h1], ?_, ?_, ?_⟩
      · dsimp [List.drop]
        rw [h2]
        exact (succ_sub_succ xs'.length n).symm
      · intro h
        dsimp [List.take]
        have h_le : n ≤ xs'.length := Nat.le_of_succ_le_succ h
        congr 1
        exact h3 h_le
      · intro h
        dsimp [List.take]
        have h_lt : xs'.length < n := Nat.lt_of_succ_lt_succ h
        congr 1
        exact h4 h_lt
