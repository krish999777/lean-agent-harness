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
    simp [myPartition, countElem]
    refine ⟨by intro x h; contradiction, by intro x h; contradiction, by intro v; rfl⟩
  | cons y ys ih =>
    have ih1 := ih.1
    have ih2 := ih.2.1
    have ih3 := ih.2.2
    have h_prod : myPartition p ys = ((myPartition p ys).1, (myPartition p ys).2) := by
      cases myPartition p ys
      rfl
    rw [h_prod]
    dsimp [myPartition]
    match h_py : p y with
    | true =>
      refine ⟨?_, ih2, ?_⟩
      · intro x hx
        cases hx with
        | head => exact h_py
        | tail _ h => exact ih1 x h
      · intro v
        by_cases hqv : y = v
        · have h3v := ih3 v
          dsimp [countElem] at h3v
          simp [hqv] at h3v
          dsimp [countElem]
          simp [hqv]
          omega
        · have h3v := ih3 v
          dsimp [countElem] at h3v
          simp [hqv] at h3v
          dsimp [countElem]
          simp [hqv]
          omega
    | false =>
      refine ⟨ih1, ?_, ?_⟩
      · intro x hx
        cases hx with
        | head => exact h_py
        | tail _ h => exact ih2 x h
      · intro v
        by_cases hqv : y = v
        · have h3v := ih3 v
          dsimp [countElem] at h3v
          simp [hqv] at h3v
          dsimp [countElem]
          simp [hqv]
          omega
        · have h3v := ih3 v
          dsimp [countElem] at h3v
          simp [hqv] at h3v
          dsimp [countElem]
          simp [hqv]
          omega
