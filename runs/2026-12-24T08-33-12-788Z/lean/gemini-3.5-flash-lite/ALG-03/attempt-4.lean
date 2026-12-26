inductive Sorted : List Nat → Prop where
  | nil : Sorted []
  | single (x : Nat) : Sorted [x]
  | cons (x y : Nat) (xs : List Nat) : x ≤ y → Sorted (y :: xs) → Sorted (x :: y :: xs)

def countElem (v : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = v then 1 else 0) + countElem v xs

def insertElem (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertElem x ys

def merge (xs ys : List Nat) : List Nat :=
  match xs with
  | [] => ys
  | x :: xs' => insertElem x (merge xs' ys)

theorem countElem_insertElem (v x : Nat) (ys : List Nat) :
    countElem v (insertElem x ys) = (if x = v then 1 else 0) + countElem v ys := by
  induction ys with
  | nil =>
    rfl
  | cons y ys ih =>
    unfold insertElem
    split
    · next h =>
      unfold countElem
      omega
    · next h =>
      unfold countElem
      rw [ih]
      omega

theorem countElem_merge (v : Nat) (xs ys : List Nat) :
    countElem v (merge xs ys) = countElem v xs + countElem v ys := by
  induction xs with
  | nil =>
    unfold merge countElem
    omega
  | cons x xs' ih =>
    unfold merge
    rw [countElem_insertElem]
    unfold countElem
    rw [ih]
    omega

theorem Sorted_insertElem (x : Nat) (ys : List Nat) (h : Sorted ys) : Sorted (insertElem x ys) := by
  induction h with
  | nil =>
    unfold insertElem
    exact Sorted.single x
  | single y =>
    unfold insertElem
    split
    · next h1 =>
      exact Sorted.cons x y [] h1 (Sorted.single y)
    · next h1 =>
      have h2 : y ≤ x := by omega
      exact Sorted.cons y x [] h2 (Sorted.single x)
  | cons y z zs h_le h_sorted ih =>
    unfold insertElem
    split
    · next h1 =>
      exact Sorted.cons x y (z :: zs) h1 (Sorted.cons y z zs h_le h_sorted)
    · next h1 =>
      unfold insertElem at ih
      split
      · next h2 =>
        have h3 : y ≤ x := by omega
        have h_sorted_xz : Sorted (x :: z :: zs) := ih
        exact Sorted.cons y x (z :: zs) h3 h_sorted_xz
      · next h2 =>
        have h3 : y ≤ z := h_le
        exact Sorted.cons y z (insertElem x zs) h3 ih

theorem Sorted_merge (xs ys : List Nat) (hxs : Sorted xs) (hys : Sorted ys) : Sorted (merge xs ys) := by
  induction hxs with
  | nil =>
    unfold merge
    exact hys
  | single x =>
    unfold merge
    exact Sorted_insertElem x ys hys
  | cons x y xs' h_le h_sorted ih =>
    unfold merge
    exact Sorted_insertElem x (merge (y :: xs') ys) (ih hys)

theorem main_theorem (xs ys : List Nat) (hxs : Sorted xs) (hys : Sorted ys) :
    Sorted (merge xs ys) ∧ ∀ v, countElem v (merge xs ys) = countElem v xs + countElem v ys := by
  constructor
  · exact Sorted_merge xs ys hxs hys
  · intro v
    exact countElem_merge v xs ys
