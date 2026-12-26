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
    simp [ih]

theorem append_assoc (l₁ l₂ l₃ : List Nat) : (l₁ ++ l₂) ++ l₃ = l₁ ++ (l₂ ++ l₃) := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih =>
    simp [ih]

theorem reverseAux_eq_append (l acc : List Nat) : reverseAux l acc = reverseAux l [] ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    change reverseAux xs (x :: acc) = reverseAux xs [x] ++ acc
    rw [ih (x :: acc), ih [x]]
    exact append_assoc (reverseAux xs []) [x] acc

theorem reverse_cons (x : Nat) (l : List Nat) : (x :: l).reverse = l.reverse ++ [x] := by
  change reverseAux (x :: l) [] = reverseAux l [] ++ [x]
  change reverseAux l [x] = reverseAux l [] ++ [x]
  exact reverseAux_eq_append l [x]

theorem enqueue_spec (x : Nat) (q : Queue) : toList (enqueue x q) = toList q ++ [x] := by
  dsimp [toList, enqueue]
  rw [reverse_cons]
  exact append_assoc q.front q.back.reverse [x]

theorem dequeue_spec (q : Queue) :
    (dequeue q = none ↔ toList q = []) ∧
    ∀ x q', dequeue q = some (x, q') → toList q = x :: toList q' := by
  rcases q with ⟨front, back⟩
  dsimp [toList, dequeue]
  rcases front with | nil_front | x fr =>
  · dsimp [dequeue]
    generalize h_rev : back.reverse = rev
    rcases rev with | nil_rev | y ys =>
    · simp [dequeue, toList]
      exact ⟨fun _ => rfl, fun x' q' h => by contradiction⟩
    · simp [dequeue, toList]
      constructor
      · intro h
        contradiction
      · intro x' q' h
        injection h with hxy hq'
        subst hxy hq'
        dsimp [toList]
        rw [h_rev]
        simp [append_nil]
  · dsimp [dequeue, toList]
    constructor
    · intro h
      contradiction
    · intro x' q' h
      injection h with hxy hq'
      subst hxy hq'
      rfl

theorem main_theorem :
    (∀ x q, toList (enqueue x q) = toList q ++ [x]) ∧
    (∀ q, (dequeue q = none ↔ toList q = []) ∧ ∀ x q', dequeue q = some (x, q') → toList q = x :: toList q') :=
  ⟨enqueue_spec, dequeue_spec⟩
