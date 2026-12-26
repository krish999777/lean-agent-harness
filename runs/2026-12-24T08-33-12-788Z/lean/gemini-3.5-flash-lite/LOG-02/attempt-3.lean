inductive Sorted : List Nat → Prop where
  | nil : Sorted []
  | single (x : Nat) : Sorted [x]
  | cons (x y : Nat) {xs : List Nat} (h : x ≤ y) (s : Sorted (y :: xs)) : Sorted (x :: y :: xs)

theorem main_theorem (xs : List Nat) (h : ¬ Sorted xs) :
    ∃ (pre suf : List Nat) (a b : Nat), xs = pre ++ a :: b :: suf ∧ b < a := by
  induction xs with
  | nil =>
    have s : Sorted [] := Sorted.nil
    exact False.elim (h s)
  | cons x rest ih =>
    cases rest with
    | nil =>
      have s : Sorted [x] := Sorted.single x
      exact False.elim (h s)
    | cons y ys =>
      by_cases h_le : x ≤ y
      · have h_sorted_ys : ¬ Sorted (y :: ys) := by
          intro h_s
          apply h
          exact Sorted.cons x y h_le h_s
        have ⟨pre, suf, a, b, heq, hba⟩ := ih h_sorted_ys
        use x :: pre, suf, a, b
        constructor
        · simp [heq]
        · exact hba
      · have h_lt : y < x := Nat.lt_of_not_le h_le
        use [], ys, x, y
        constructor
        · rfl
        · exact h_lt
