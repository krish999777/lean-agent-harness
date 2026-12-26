inductive Sorted : List Nat → Prop where
  | nil : Sorted []
  | single (x : Nat) : Sorted [x]
  | cons (x y : Nat) (xs : List Nat) : x ≤ y → Sorted (y :: xs) → Sorted (x :: y :: xs)

def countElem (v : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = v then 1 else 0) + countElem v xs

def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

def merge (xs ys : List Nat) : List Nat :=
  match xs with
  | [] => ys
  | x :: xs' => insert x (merge xs' ys)

theorem countElem_insert (v x : Nat) (ys : List Nat) :
    countElem v (insert x ys) = (if x = v then 1 else 0) + countElem v ys := by
  induction ys with
  | nil =>
    rfl
  | cons y ys ih =>
    dsimp [insert]
    split
    · next h =>
      dsimp [countElem]
      omega
    · next h =>
      dsimp [countElem]
      rw [ih]
      omega

theorem countElem_merge (v : Nat) (xs ys : List Nat) :
    countElem v (merge xs ys) = countElem v xs + countElem v ys := by
  induction xs with
  | nil =>
    rfl
  | cons x xs' ih =>
    dsimp [merge]
    rw [countElem_insert]
    dsimp [countElem]
    rw [ih]
    omega

theorem Sorted_insert (x : Nat) (ys : List Nat) (h : Sorted ys) : Sorted (insert x ys) := by
  induction h with
  | nil =>
    dsimp [insert]
    exact Sorted.single x
  | single y =>
    dsimp [insert]
    split
    · next h1 =>
      exact Sorted.cons x y [] h1 (Sorted.single y)
    · next h1 =>
      have h2 : y ≤ x := by omega
      exact Sorted.cons y x [] h2 (Sorted.single x)
  | cons y z zs h_le h_sorted ih =>
    dsimp [insert]
    split
    · next h1 =>
      exact Sorted.cons x y (z :: zs) h1 (Sorted.cons y z zs h_le h_sorted)
    · next h1 =>
      dsimp [insert] at ih
      split
      · next h2 =>
        have h3 : y ≤ x := by omega
        exact Sorted.cons y x (z :: zs) h3 (Sorted.cons x z zs h2 h_sorted)
      · next h2 =>
        exact Sorted.cons y z (insert x zs) h_le ih

theorem Sorted_merge (xs ys : List Nat) (hxs : Sorted xs) (hys : Sorted ys) : Sorted (merge xs ys) := by
  induction hxs with
  | nil =>
    dsimp [merge]
    exact hys
  | single x =>
    dsimp [merge]
    exact Sorted_insert x ys hys
  | cons x y xs' h_le h_sorted ih =>
    dsimp [merge]
    exact Sorted_insert x (merge (y :: xs') ys) (ih hys)

theorem main_theorem (xs ys : List Nat) (hxs : Sorted xs) (hys : Sorted ys) :
    Sorted (merge xs ys) ∧ ∀ v, countElem v (merge xs ys) = countElem v xs + countElem v ys := by
  constructor
  · exact Sorted_merge xs ys hxs hys
  · intro v
    exact countElem_merge v xs ys
