structure Queue where
  front : List Nat
  back : List Nat

def toList (q : Queue) : List Nat :=
  q.front ++ q.back.reverse

def enqueue (x : Nat) (q : Queue) : Queue :=
  { front := q.front, back := x :: q.back }

def dequeue (q : Queue) : Option (Nat × Queue) :=
  match q.front with
  | x :: xs => some (x, { front := xs, back := q.back })
  | [] =>
    match q.back.reverse with
    | [] => none
    | x :: xs => some (x, { front := xs, back := [] })

private theorem append_nil' (l : List Nat) : l ++ [] = l := by
  induction l with
  | nil => rfl
  | cons a t ih => exact congrArg (List.cons a) ih

private theorem append_assoc' (l1 l2 l3 : List Nat) :
    (l1 ++ l2) ++ l3 = l1 ++ (l2 ++ l3) := by
  induction l1 with
  | nil => rfl
  | cons a t ih => exact congrArg (List.cons a) ih

private theorem reverseAux_eq (l r : List Nat) :
    List.reverseAux l r = List.reverseAux l [] ++ r := by
  induction l generalizing r with
  | nil => rfl
  | cons a t ih =>
    calc
      List.reverseAux (a :: t) r = List.reverseAux t (a :: r) := rfl
      _ = List.reverseAux t [] ++ (a :: r) := ih (a :: r)
      _ = List.reverseAux t [] ++ ([a] ++ r) := rfl
      _ = (List.reverseAux t [] ++ [a]) ++ r := (append_assoc' (List.reverseAux t []) [a] r).symm
      _ = List.reverseAux t [a] ++ r := congrArg (· ++ r) (ih [a]).symm
      _ = List.reverseAux (a :: t) [] ++ r := rfl

private theorem reverse_cons' (a : Nat) (l : List Nat) :
    (a :: l).reverse = l.reverse ++ [a] :=
  reverseAux_eq l [a]

private theorem toList_enqueue (x : Nat) (q : Queue) :
    toList (enqueue x q) = toList q ++ [x] :=
  calc
    toList (enqueue x q) = q.front ++ (x :: q.back).reverse := rfl
    _ = q.front ++ (q.back.reverse ++ [x]) := congrArg (q.front ++ ·) (reverse_cons' x q.back)
    _ = (q.front ++ q.back.reverse) ++ [x] := (append_assoc' q.front q.back.reverse [x]).symm
    _ = toList q ++ [x] := rfl

private theorem dequeue_none_iff (q : Queue) :
    dequeue q = none ↔ toList q = [] := by
  cases q with
  | mk front back =>
    cases front with
    | cons x xs =>
      change some (x, { front := xs, back := back }) = none ↔ x :: (xs ++ back.reverse) = []
      exact ⟨fun h => Option.noConfusion h, fun h => List.noConfusion h⟩
    | nil =>
      unfold dequeue toList
      dsimp only
      generalize back.reverse = rev
      cases rev with
      | nil =>
        exact ⟨fun _ => rfl, fun _ => rfl⟩
      | cons x xs =>
        change some (x, { front := xs, back := [] }) = none ↔ x :: xs = []
        exact ⟨fun h => Option.noConfusion h, fun h => List.noConfusion h⟩

private theorem dequeue_some (q : Queue) (x : Nat) (q' : Queue)
    (h : dequeue q = some (x, q')) : toList q = x :: toList q' := by
  cases q with
  | mk front back =>
    cases front with
    | cons y ys =>
      change some (y, { front := ys, back := back }) = some (x, q') at h
      injection h with hpair
      injection hpair with hx hq
      cases hx
      cases hq
      rfl
    | nil =>
      unfold dequeue at h
      unfold toList
      dsimp only at h ⊢
      revert h
      generalize back.reverse = rev
      intro h
      cases rev with
      | nil =>
        change none = some (x, q') at h
        exact Option.noConfusion h
      | cons y ys =>
        change some (y, { front := ys, back := [] }) = some (x, q') at h
        injection h with hpair
        injection hpair with hx hq
        cases hx
        cases hq
        exact congrArg (List.cons y) (append_nil' ys).symm

theorem main_theorem :
    (∀ x q, toList (enqueue x q) = toList q ++ [x]) ∧
    (∀ q, (dequeue q = none ↔ toList q = []) ∧
      ∀ x q', dequeue q = some (x, q') → toList q = x :: toList q') :=
  ⟨toList_enqueue, fun q => ⟨dequeue_none_iff q, fun x q' h => dequeue_some q x q' h⟩⟩
