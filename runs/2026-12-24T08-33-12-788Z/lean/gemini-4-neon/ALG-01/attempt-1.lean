inductive NoDup : List Nat → Prop where
  | nil : NoDup []
  | cons {x : Nat} {xs : List Nat} : x ∉ xs → NoDup xs → NoDup (x :: xs)

def memBool (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x = y then true else memBool x ys

def dedup : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let rest := dedup xs
    if memBool x rest = true then rest else x :: rest

theorem memBool_eq_true_iff (x : Nat) (xs : List Nat) :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil =>
    simp [memBool]
  | cons y ys ih =>
    simp only [memBool]
    by_cases h : x = y
    · rw [if_pos h]
      simp [h]
    · rw [if_neg h]
      simp [h, ih]

theorem dedup_nodup (xs : List Nat) : NoDup (dedup xs) := by
  induction xs with
  | nil =>
    exact NoDup.nil
  | cons x xs ih =>
    simp only [dedup]
    by_cases h : memBool x (dedup xs) = true
    · rw [if_pos h]
      exact ih
    · rw [if_neg h]
      have hnot : x ∉ dedup xs := by
        rw [← memBool_eq_true_iff]
        exact h
      exact NoDup.cons hnot ih

theorem mem_dedup_iff (xs : List Nat) (x : Nat) :
    x ∈ dedup xs ↔ x ∈ xs := by
  induction xs with
  | nil =>
    simp [dedup]
  | cons y ys ih =>
    simp only [dedup]
    by_cases h : memBool y (dedup ys) = true
    · rw [if_pos h]
      have hy : y ∈ dedup ys := (memBool_eq_true_iff y (dedup ys)).mp h
      constructor
      · intro hx
        simp [ih.mp hx]
      · intro hx
        simp at hx
        cases hx with
        | inl heq =>
          rw [heq]
          exact hy
        | inr hys =>
          exact ih.mpr hys
    · rw [if_neg h]
      simp [ih]

theorem main_theorem :
    ∀ (xs : List Nat), NoDup (dedup xs) ∧ ∀ (x : Nat), x ∈ dedup xs ↔ x ∈ xs := by
  intro xs
  exact ⟨dedup_nodup xs, mem_dedup_iff xs⟩
