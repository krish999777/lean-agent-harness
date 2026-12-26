lemma succ_sub_succ (a b : Nat) : (a + 1) - (b + 1) = a - b := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih => rw [ih]

lemma take_drop_lemma (n : Nat) (xs : List Nat) :
  xs.take n ++ xs.drop n = xs ∧
  (xs.drop n).length = xs.length - n ∧
  (n ≤ xs.length → (xs.take n).length = n) ∧
  (xs.length < n → (xs.take n).length = xs.length) := by
  induction n generalizing xs with
  | zero =>
    refine ⟨by rfl, by simp, fun _ => rfl, fun h => by omega⟩
  | succ n ih =>
    cases xs with
    | nil =>
      refine ⟨by rfl, by rfl, fun h => by omega, fun _ => rfl⟩
    | cons x xs' =>
      rcases ih xs' with ⟨h1, h2, h3, h4⟩
      refine ⟨by simp [h1], ?_, ?_, ?_⟩
      · simp [h2, succ_sub_succ]
      · intro h
        have h_le : n ≤ xs'.length := by omega
        simp [h3 h_le]
      · intro h
        have h_lt : xs'.length < n := by omega
        simp [h4 h_lt]

theorem main_theorem (xs : List Nat) (n : Nat) :
  xs.take n ++ xs.drop n = xs ∧
  (xs.drop n).length = xs.length - n ∧
  (n ≤ xs.length → (xs.take n).length = n) ∧
  (xs.length < n → (xs.take n).length = xs.length) :=
  take_drop_lemma n xs
