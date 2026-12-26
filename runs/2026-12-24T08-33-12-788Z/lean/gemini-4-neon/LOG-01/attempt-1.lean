private theorem zero_le : ∀ n : Nat, 0 ≤ n
  | 0 => Nat.le.refl
  | n + 1 => Nat.le.step (zero_le n)

private theorem succ_le_succ {a : Nat} : ∀ {b : Nat}, a ≤ b → a + 1 ≤ b + 1
  | _, Nat.le.refl => Nat.le.refl
  | _, Nat.le.step h => Nat.le.step (succ_le_succ h)

private theorem le_add_left (a : Nat) : ∀ b : Nat, b ≤ a + b
  | 0 => zero_le a
  | b + 1 => succ_le_succ (le_add_left a b)

private theorem le_add_right_of_le {x y : Nat} (h : x ≤ y) : ∀ z : Nat, x ≤ y + z
  | 0 => h
  | z + 1 => Nat.le.step (le_add_right_of_le h z)

theorem main_theorem : ∀ (xs : List Nat), ∃ (M : Nat), ∀ x ∈ xs, x < M
  | [] => ⟨0, fun _ h => by cases h⟩
  | a :: as =>
    match main_theorem as with
    | ⟨M, hM⟩ =>
      Exists.intro (M + a + 1) fun _ h => by
        cases h
        · exact succ_le_succ (le_add_left M _)
        · rename_i h'
          exact Nat.le.step (le_add_right_of_le (hM _ h') _)
