inductive NoDup : List Nat → Prop where
| nil : NoDup []
| cons {x : Nat} {xs : List Nat} : x ∉ xs → NoDup xs → NoDup (x :: xs)

def member (x : Nat) : List Nat → Bool
| [] => false
| y :: ys =>
  match Nat.decEq x y with
  | Decidable.isTrue _ => true
  | Decidable.isFalse _ => member x ys

lemma member_eq_true (x : Nat) (xs : List Nat) : member x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil =>
    simp [member]
  | cons y ys ih =>
    dsimp [member]
    cases Nat.decEq x y with
    | isTrue h =>
      simp [h]
      constructor
      · intro _
        subst h
        exact List.Mem.head ys
      · intro _
        rfl
    | isFalse h =>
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

lemma member_eq_false (x : Nat) (xs : List Nat) : member x xs = false ↔ x ∉ xs := by
  induction xs with
  | nil =>
    simp [member]
  | cons y ys ih =>
    dsimp [member]
    cases Nat.decEq x y with
    | isTrue h =>
      simp [h]
      intro h_mem
      subst h
      exact h_mem (List.Mem.head ys)
    | isFalse h =>
      simp [h]
      constructor
      · intro h2 h_mem
        cases h_mem with
        | head => contradiction
        | tail _ h_mem =>
          exact (ih.mp h2) h_mem
      · intro h_not
        apply ih.mpr
        intro h_mem
        apply h_not
        exact List.Mem.tail y h_mem

def dedup : List Nat → List Nat
| [] => []
| x :: xs =>
  let rest := dedup xs
  match member x rest with
  | true => rest
  | false => x :: rest

lemma mem_dedup (xs : List Nat) (x : Nat) : x ∈ dedup xs ↔ x ∈ xs := by
  induction xs with
  | nil =>
    simp [dedup]
  | cons y ys ih =>
    dsimp [dedup]
    generalize h_rest : dedup ys = rest
    cases h_mem : member y rest with
    | true =>
      dsimp
      rw [h_rest]
      rw [ih]
      constructor
      · intro h
        exact List.Mem.tail y h
      · intro h
        cases h with
        | head =>
          rw [member_eq_true] at h_mem
          rw [h_rest] at h_mem
          subst h
          exact h_mem
        | tail _ h_ys =>
          exact h_ys
    | false =>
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
    cases h_mem : member y rest with
    | true =>
      dsimp
      rw [h_rest]
      exact h_nodup_rest
    | false =>
      dsimp
      rw [member_eq_false] at h_mem
      exact NoDup.cons h_mem h_nodup_rest

theorem main_theorem (xs : List Nat) : NoDup (dedup xs) ∧ ∀ (x : Nat), x ∈ dedup xs ↔ x ∈ xs := by
  constructor
  · exact nodup_dedup xs
  · intro x
    exact mem_dedup xs x

#print axioms main_theorem
