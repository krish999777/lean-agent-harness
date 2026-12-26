def countElem (v : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if x = v then 1 + countElem v xs else countElem v xs

def myPartition (p : Nat → Bool) : List Nat → List Nat × List Nat
  | [] => ([], [])
  | x :: xs =>
    match myPartition p xs with
    | (ys, zs) =>
      match p x with
      | true => (x :: ys, zs)
      | false => (ys, x :: zs)

theorem main_theorem (p : Nat → Bool) (xs : List Nat) :
    (∀ x ∈ (myPartition p xs).1, p x = true) ∧
    (∀ x ∈ (myPartition p xs).2, p x = false) ∧
    (∀ v, countElem v (myPartition p xs).1 + countElem v (myPartition p xs).2 = countElem v xs) := by
  induction xs with
  | nil =>
    dsimp [myPartition, countElem]
    exact ⟨by intro x h; cases h, ⟨by intro x h; cases h, by intro v; rfl⟩⟩
  | cons y ys ih =>
    generalize h_mp : myPartition p ys = m
    cases m with
    | mk ys1 ys2 =>
      have ih1 : ∀ x ∈ ys1, p x = true := by
        have := ih.1
        rw [h_mp] at this
        exact this
      have ih2 : ∀ x ∈ ys2, p x = false := by
        have := ih.2.1
        rw [h_mp] at this
        exact this
      have ih3 : ∀ v, countElem v ys1 + countElem v ys2 = countElem v ys := by
        have := ih.2.2
        rw [h_mp] at this
        exact this
      dsimp [myPartition]
      rw [h_mp]
      cases h_py : p y with
      | true =>
        refine ⟨?_, ih2, ?_⟩
        · intro x hx
          cases hx with
          | head => exact h_py
          | tail _ h => exact ih1 x h
        · intro v
          dsimp [countElem]
          by_cases hqv : y = v
          · rw [if_pos hqv]
            have h3 := ih3 v
            omega
          · rw [if_neg hqv]
            have h3 := ih3 v
            omega
      | false =>
        refine ⟨ih1, ?_, ?_⟩
        · intro x hx
          cases hx with
          | head => exact h_py
          | tail _ h => exact ih2 x h
        · intro v
          dsimp [countElem]
          by_cases hqv : y = v
          · rw [if_pos hqv]
            have h3 := ih3 v
            omega
          · rw [if_neg hqv]
            have h3 := ih3 v
            omega
