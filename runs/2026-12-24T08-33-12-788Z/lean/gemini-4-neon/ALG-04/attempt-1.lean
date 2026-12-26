def countElem (v : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => if y = v then countElem v ys + 1 else countElem v ys

def removeFirst (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y = x then ys else y :: removeFirst x ys

private theorem not_mem_nil {x : Nat} (h : x ∈ ([] : List Nat)) : False := by
  cases h

private theorem mem_cons_elim {x y : Nat} {ys : List Nat} (h : x ∈ y :: ys) :
    x = y ∨ x ∈ ys := by
  cases h
  · exact Or.inl rfl
  · rename_i h'
    exact Or.inr h'

theorem removeFirst_length (x : Nat) (xs : List Nat) :
    x ∈ xs → (removeFirst x xs).length + 1 = xs.length := by
  induction xs with
  | nil =>
    intro h
    exact False.elim (not_mem_nil h)
  | cons y ys ih =>
    intro h
    simp only [removeFirst]
    if hyx : y = x then
      simp only [if_pos hyx]
      rfl
    else
      simp only [if_neg hyx]
      have hmem : x ∈ ys := by
        cases mem_cons_elim h with
        | inl heq => exact False.elim (hyx heq.symm)
        | inr htail => exact htail
      have hlen := ih hmem
      show (removeFirst x ys).length + 1 + 1 = ys.length + 1
      exact congrArg (· + 1) hlen

theorem countElem_removeFirst_eq (x : Nat) (xs : List Nat) :
    x ∈ xs → countElem x (removeFirst x xs) + 1 = countElem x xs := by
  induction xs with
  | nil =>
    intro h
    exact False.elim (not_mem_nil h)
  | cons y ys ih =>
    intro h
    simp only [removeFirst]
    if hyx : y = x then
      simp only [if_pos hyx, countElem]
    else
      simp only [if_neg hyx, countElem]
      have hmem : x ∈ ys := by
        cases mem_cons_elim h with
        | inl heq => exact False.elim (hyx heq.symm)
        | inr htail => exact htail
      exact ih hmem

theorem countElem_removeFirst_ne (x v : Nat) (hvx : v ≠ x) (xs : List Nat) :
    countElem v (removeFirst x xs) = countElem v xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [removeFirst]
    if hyx : y = x then
      have hyv : ¬y = v := fun h => hvx (h.symm.trans hyx)
      simp only [if_pos hyx, countElem, if_neg hyv]
    else
      simp only [if_neg hyx, countElem]
      if hyv : y = v then
        simp only [if_pos hyv]
        exact congrArg (· + 1) ih
      else
        simp only [if_neg hyv]
        exact ih

theorem main_theorem :
    ∀ (x : Nat) (xs : List Nat),
      x ∈ xs →
        (removeFirst x xs).length + 1 = xs.length ∧
        countElem x (removeFirst x xs) + 1 = countElem x xs ∧
        ∀ v, v ≠ x → countElem v (removeFirst x xs) = countElem v xs := by
  intro x xs hmem
  exact ⟨removeFirst_length x xs hmem,
         countElem_removeFirst_eq x xs hmem,
         fun v hvx => countElem_removeFirst_ne x v hvx xs⟩
