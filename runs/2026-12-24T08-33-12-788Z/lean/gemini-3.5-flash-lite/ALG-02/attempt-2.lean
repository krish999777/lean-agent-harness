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
    exact ⟨by intro x h; cases h, by intro x h; cases h, by intro v; rfl⟩
  | cons y ys ih =>
    have ih1 := ih.1
    have ih2 := ih.2.1
    have ih3 := ih.2.2
    generalize h_mp : myPartition p ys = m
    cases m with
    | mk ys1 ys2 =>
      rw [h_mp] at ih1 ih2 ih3
      dsimp [myPartition]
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
            dsimp [countElem] at h3
            omega
          · rw [if_neg hqv]
            have h3 := ih3 v
            dsimp [countElem] at h3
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
            dsimp [countElem] at h3
            omega
          · rw [if_neg hqv]
            have h3 := ih3 v
            dsimp [countElem] at h3
            omega
