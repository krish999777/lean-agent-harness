inductive NoDup : List Nat → Prop where
| nil : NoDup []
| cons {x : Nat} {xs : List Nat} : ¬ (x ∈ xs) → NoDup xs → NoDup (x :: xs)

def member (x : Nat) : List Nat → Bool
| [] => false
| y :: ys => if x = y then true else member x ys

lemma member_true (x : Nat) (xs : List Nat) : member x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil =>
    simp [member]
  | cons y ys ih =>
    dsimp [member]
    split
    · next h =>
      subst h
      simp
      constructor
      · intro _
        exact List.Mem.head ys
      · intro _
        rfl
    · next h =>
      simp [h]
      constructor
      · intro h2
        exact List.Mem.tail y (ih.mp h2)
      · intro h2
        apply ih.mpr
        cases h2 with
        | head =>
          contradiction
        | tail _ h_mem =>
          exact h_mem

lemma member_false (x : Nat) (xs : List Nat) : member x xs = false ↔ ¬ (x ∈ xs) := by
  induction xs with
  | nil =>
    simp [member]
  | cons y ys ih =>
    dsimp [member]
    split
    · next h =>
      subst h
      simp
      intro h_mem
      exact h_mem (List.Mem.head ys)
    · next h =>
      simp [h]
      constructor
      · intro h2 h_mem
        cases h_mem with
        | head =>
          exact h h_mem
        | tail _ h_sub =>
          exact (ih.mp h2) h_sub
      · intro h_not
        apply ih.mpr
        intro h_sub
        apply h_not
        exact List.Mem.tail y h_sub

def dedup : List Nat → List Nat
| [] => []
| x :: xs =>
  let rest := dedup xs
  if member x rest then rest else x :: rest

lemma mem_dedup (xs : List Nat) (x : Nat) : x ∈ dedup xs ↔ x ∈ xs := by
  induction xs with
  | nil =>
    simp [dedup]
  | cons y ys ih =>
    dsimp [dedup]
    generalize h_rest : dedup ys = rest
    split
    · next h_mem =>
      dsimp
      rw [h_rest]
      rw [ih]
      constructor
      · intro h
        exact List.Mem.tail y h
      · intro h
        cases h with
        | head =>
          have h2 := (member_true y rest).mp h_mem
          rw [h_rest] at h2
          subst h
          exact h2
        | tail _ h_ys =>
          exact h_ys
    · next h_mem =>
      dsimp
      constructor
      · intro h
        cases h with
        | head =>
          exact List.Mem.head ys
        | tail _ h_rest_mem =>
          have h_ys_mem : x ∈ ys := by
            rw [← ih]
            rw [h_rest]
            exact h_rest_mem
          exact List.Mem.tail y h_ys_mem
      · intro h
        cases h with
        | head =>
          subst h
          exact List.Mem.head rest
        | tail _ h_ys =>
          have h_rest_mem : x ∈ rest := by
            rw [ih]
            exact h_ys
          exact List.Mem.tail y h_rest_mem

lemma nodup_dedup (xs : List Nat) : NoDup (dedup xs) := by
  induction xs with
  | nil =>
    simp [dedup]
    exact NoDup.nil
  | cons y ys ih =>
    dsimp [dedup]
    generalize h_rest : dedup ys = rest
    have h_nodup_rest : NoDup rest := by
      rw [← h_rest]
      exact ih
    split
    · next h_mem =>
      dsimp
      rw [h_rest]
      exact h_nodup_rest
    · next h_mem =>
      dsimp
      have h_not_mem := (member_false y rest).mp h_mem
      rw [h_rest] at h_not_mem
      exact NoDup.cons h_not_mem h_nodup_rest

theorem main_theorem (xs : List Nat) : NoDup (dedup xs) ∧ ∀ (x : Nat), x ∈ dedup xs ↔ x ∈ xs := by
  constructor
  · exact nodup_dedup xs
  · intro x
    exact mem_dedup xs x

#print axioms main_theorem
