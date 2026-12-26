private theorem mem_nil_false {α : Type} {x : α} (h : x ∈ ([] : List α)) : False := by
  cases h

private theorem mem_cons_elim {α : Type} {x a : α} {as : List α} (h : x ∈ a :: as) :
    x = a ∨ x ∈ as := by
  cases h
  · exact Or.inl rfl
  · rename_i h'
    exact Or.inr h'

private theorem filter_cons_of_true (p : Nat → Bool) (a : Nat) (as : List Nat) (h : p a = true) :
    (a :: as).filter p = a :: as.filter p := by
  simp [List.filter, h]

private theorem filter_cons_of_false (p : Nat → Bool) (a : Nat) (as : List Nat) (h : p a = false) :
    (a :: as).filter p = as.filter p := by
  simp [List.filter, h]

private theorem filter_length_le (p : Nat → Bool) (xs : List Nat) :
    (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil =>
    exact Nat.le.refl
  | cons a as ih =>
    cases hpa : p a with
    | false =>
      rw [filter_cons_of_false p a as hpa]
      exact Nat.le.step ih
    | true =>
      rw [filter_cons_of_true p a as hpa]
      exact Nat.succ_le_succ ih

theorem main_theorem :
    ∀ (p : Nat → Bool) (xs : List Nat),
      (∃ x ∈ xs, p x = false) → (xs.filter p).length < xs.length := by
  intro p xs
  induction xs with
  | nil =>
    intro ⟨_, hmem, _⟩
    exact False.elim (mem_nil_false hmem)
  | cons a as ih =>
    intro ⟨x, hmem, hpx⟩
    cases mem_cons_elim hmem with
    | inl hxa =>
      have hpa : p a = false := by
        rw [← hxa]
        exact hpx
      rw [filter_cons_of_false p a as hpa]
      exact Nat.succ_le_succ (filter_length_le p as)
    | inr hmem_as =>
      have hlt : (as.filter p).length < as.length := ih ⟨x, hmem_as, hpx⟩
      cases hpa : p a with
      | false =>
        rw [filter_cons_of_false p a as hpa]
        exact Nat.le.step hlt
      | true =>
        rw [filter_cons_of_true p a as hpa]
        exact Nat.succ_le_succ hlt
