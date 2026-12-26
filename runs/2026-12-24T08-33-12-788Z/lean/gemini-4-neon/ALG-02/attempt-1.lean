def countElem (v : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs =>
    match x == v with
    | true => countElem v xs + 1
    | false => countElem v xs

def myPartition (p : Nat → Bool) : List Nat → List Nat × List Nat
  | [] => ([], [])
  | x :: xs =>
    let res := myPartition p xs
    match p x with
    | true => (x :: res.1, res.2)
    | false => (res.1, x :: res.2)

private theorem mem_nil_elim {α : Type} {x : α} (h : x ∈ ([] : List α)) : False := by
  cases h

private theorem mem_cons_elim {α : Type} {x a : α} {as : List α} (h : x ∈ a :: as) :
    x = a ∨ x ∈ as := by
  cases h
  · exact Or.inl rfl
  · exact Or.inr (by assumption)

theorem main_theorem :
    ∀ (p : Nat → Bool) (xs : List Nat),
      (∀ x ∈ (myPartition p xs).1, p x = true) ∧
      (∀ x ∈ (myPartition p xs).2, p x = false) ∧
      (∀ v, countElem v (myPartition p xs).1 + countElem v (myPartition p xs).2 = countElem v xs) := by
  intro p xs
  induction xs with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact False.elim (mem_nil_elim hx)
    · intro x hx
      exact False.elim (mem_nil_elim hx)
    · intro _
      rfl
  | cons a as ih =>
    cases ih with
    | intro ih1 ih23 =>
      cases ih23 with
      | intro ih2 ih3 =>
        cases hpa : p a with
        | true =>
          have hpart :
              myPartition p (a :: as) = (a :: (myPartition p as).1, (myPartition p as).2) := by
            simp only [myPartition, hpa]
          rw [hpart]
          dsimp only
          refine ⟨?_, ?_, ?_⟩
          · intro x hx
            cases mem_cons_elim hx with
            | inl hxa =>
              rw [hxa]
              exact hpa
            | inr hmem =>
              exact ih1 x hmem
          · intro x hx
            exact ih2 x hx
          · intro v
            cases hEq : (a == v) with
            | true =>
              simp only [countElem, hEq]
              rw [Nat.add_assoc, Nat.add_comm 1 (countElem v (myPartition p as).2), ← Nat.add_assoc, ih3 v]
            | false =>
              simp only [countElem, hEq]
              exact ih3 v
        | false =>
          have hpart :
              myPartition p (a :: as) = ((myPartition p as).1, a :: (myPartition p as).2) := by
            simp only [myPartition, hpa]
          rw [hpart]
          dsimp only
          refine ⟨?_, ?_, ?_⟩
          · intro x hx
            exact ih1 x hx
          · intro x hx
            cases mem_cons_elim hx with
            | inl hxa =>
              rw [hxa]
              exact hpa
            | inr hmem =>
              exact ih2 x hmem
          · intro v
            cases hEq : (a == v) with
            | true =>
              simp only [countElem, hEq]
              rw [← Nat.add_assoc, ih3 v]
            | false =>
              simp only [countElem, hEq]
              exact ih3 v
