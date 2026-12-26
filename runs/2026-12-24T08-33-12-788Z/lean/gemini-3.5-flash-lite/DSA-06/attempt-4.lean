structure Queue where
  front : List Nat
  back : List Nat

def toList (q : Queue) : List Nat :=
  q.front ++ q.back.reverse

def enqueue (x : Nat) (q : Queue) : Queue :=
  { front := q.front, back := x :: q.back }

def dequeue (q : Queue) : Option (Nat × Queue) :=
  match q.front with
  | x :: fr => some (x, { front := fr, back := q.back })
  | [] =>
    match q.back.reverse with
    | [] => none
    | x :: fr => some (x, { front := fr, back := [] })

theorem append_nil (l : List Nat) : l ++ [] = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change x :: (xs ++ []) = x :: xs
    rw [ih]

theorem append_assoc (l₁ l₂ l₃ : List Nat) : (l₁ ++ l₂) ++ l₃ = l₁ ++ (l₂ ++ l₃) := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih =>
    change x :: ((xs ++ l₂) ++ l₃) = x :: (xs ++ (l₂ ++ l₃))
    rw [ih]

theorem reverseAux_append (l acc : List Nat) : List.reverseAux l acc = List.reverseAux l [] ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    dsimp [List.reverseAux]
    rw [ih (x :: acc), ih [x]]
    exact (append_assoc (List.reverseAux xs []) [x] acc).symm

theorem reverse_cons (x : Nat) (l : List Nat) : (x :: l).reverse = l.reverse ++ [x] := by
  unfold List.reverse
  dsimp [List.reverseAux]
  exact reverseAux_append l [x]

theorem enqueue_spec (x : Nat) (q : Queue) : toList (enqueue x q) = toList q ++ [x] := by
  dsimp [toList, enqueue]
  rw [reverse_cons]
  exact (append_assoc q.front q.back.reverse [x]).symm

theorem dequeue_spec (q : Queue) :
    (dequeue q = none ↔ toList q = []) ∧
    ∀ x q', dequeue q = some (x, q') → toList q = x :: toList q' := by
  rcases q with ⟨front, back⟩
  dsimp [toList, dequeue]
  cases front with
  | nil =>
    dsimp [dequeue]
    generalize h_rev : back.reverse = rev
    cases rev with
    | nil =>
      constructor
      · intro _
        dsimp [toList]
        rw [h_rev]
      · intro x' q' h
        contradiction
    | cons y ys =>
      constructor
      · intro h
        cases h
      · intro x' q' h
        injection h with h1 h2
        subst h1
        subst h2
        dsimp [toList]
        rw [h_rev]
        rfl
  | cons x fr =>
    dsimp [dequeue, toList]
    constructor
    · intro h
      cases h
    · intro x' q' h
      injection h with h1 h2
      subst h1
      subst h2
      rfl

theorem main_theorem :
    (∀ x q, toList (enqueue x q) = toList q ++ [x]) ∧
    (∀ q, (dequeue q = none ↔ toList q = []) ∧ ∀ x q', dequeue q = some (x, q') → toList q = x :: toList q') :=
  ⟨enqueue_spec, dequeue_spec⟩
