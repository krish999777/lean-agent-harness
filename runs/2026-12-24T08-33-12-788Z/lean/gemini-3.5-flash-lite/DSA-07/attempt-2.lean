def unsnoc (s : List Char) : Option (List Char × Char) :=
  match s with
  | [] => none
  | x :: xs =>
    match unsnoc xs with
    | none => some ([], x)
    | some (init, last) => some (x :: init, last)

theorem unsnoc_nil : unsnoc [] = none := rfl

theorem unsnoc_singleton (x : Char) : unsnoc [x] = some ([], x) := rfl

theorem unsnoc_append (l : List Char) (c : Char) : unsnoc (l ++ [c]) = some (l, c) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold unsnoc
    rw [ih]

theorem unsnoc_eq (s : List Char) (init : List Char) (last : Char) (h : unsnoc s = some (init, last)) : s = init ++ [last] := by
  induction s generalizing init last with
  | nil =>
    contradiction
  | cons x xs ih =>
    cases hxs : unsnoc xs with
    | none =>
      unfold unsnoc at h
      rw [hxs] at h
      cases h
      rfl
    | some p =>
      rcases p with ⟨init', last'⟩
      unfold unsnoc at h
      rw [hxs] at h
      cases h
      have := ih init' last' hxs
      subst this
      rfl

theorem unsnoc_eq_none (s : List Char) : unsnoc s = none ↔ s = [] := by
  constructor
  · intro h
    cases s with
    | nil => rfl
    | cons x xs =>
      unfold unsnoc at h
      generalize hxs : unsnoc xs = u at h
      cases u with
      | none => contradiction
      | some p =>
        rcases p with ⟨init, last⟩
        contradiction
  · intro h
    subst h
    rfl

theorem length_append (a b : List Char) : (a ++ b).length = a.length + b.length := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    change (xs ++ b).length + 1 = xs.length + b.length + 1
    rw [ih]

theorem reverse_append_singleton (l : List Char) (c : Char) : (l ++ [c]).reverse = c :: l.reverse := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have h1 : (x :: xs ++ [c]).reverse = (xs ++ [c]).reverse ++ [x] := rfl
    rw [h1, ih]
    rfl

theorem list_append_cancel_right (a b : List Char) (c : Char) (h : a ++ [c] = b ++ [c]) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys =>
      cases h
  | cons x xs ih =>
    cases b with
    | nil =>
      cases h
    | cons y ys =>
      cases h
      next h1 h2 =>
        have ih_res := ih ys c h2
        subst ih_res
        subst h1
        rfl

def isPalindromeAux : Nat → List Char → Bool
  | 0, _ => true
  | n + 1, l =>
    match unsnoc l with
    | none => true
    | some ([], _) => true
    | some (x :: xs, last) =>
      if x = last then isPalindromeAux n xs else false

def isPalindrome (s : List Char) : Bool :=
  isPalindromeAux s.length s

theorem isPalindromeAux_correct (n : Nat) (l : List Char) (h : l.length ≤ n) :
    isPalindromeAux n l = true ↔ l = l.reverse := by
  induction n generalizing l with
  | zero =>
    have hl : l = [] := by
      cases l with
      | nil => rfl
      | cons x xs =>
        have h_len : (x :: xs).length ≤ 0 := h
        contradiction
    subst hl
    constructor
    · intro _ ; rfl
    · intro _ ; rfl
  | succ n ih =>
    unfold isPalindromeAux
    cases h_uns : unsnoc l with
    | none =>
      have hl : l = [] := (unsnoc_eq_none l).mp h_uns
      subst hl
      constructor
      · intro _ ; rfl
      · intro _ ; rfl
    | some p =>
      rcases p with ⟨init, last⟩
      have hl : l = init ++ [last] := unsnoc_eq l init last h_uns
      cases init with
      | nil =>
        subst hl
        constructor
        · intro _ ; rfl
        · intro _ ; rfl
      | cons x xs =>
        subst hl
        have h_uns_app : unsnoc ((x :: xs) ++ [last]) = some (x :: xs, last) := unsnoc_append (x :: xs) last
        rw [h_uns_app]
        have h_len_l : ((x :: xs) ++ [last]).length ≤ n + 1 := h
        have h_len_app : ((x :: xs) ++ [last]).length = (x :: xs).length + 1 := length_append (x :: xs) [last]
        rw [h_len_app] at h_len_l
        have h_len_xs_succ : (x :: xs).length ≤ n := Nat.le_of_succ_le_succ h_len_l
        have h_len_xs_length : (x :: xs).length = (xs.length).succ := rfl
        rw [h_len_xs_length] at h_len_xs_succ
        have h_len_xs : xs.length ≤ n := Nat.le_of_succ_le_succ h_len_xs_succ
        constructor
        · intro h_if
          split_ifs at h_if with h_xl
          · constructor
            · exact h_xl
            · rw [ih xs h_len_xs] at h_if
              exact h_if
          · contradiction
        · intro h_eq
          rw [reverse_append_singleton] at h_eq
          have h_head : x = last := by
            cases h_eq
            rfl
          have h_tail : xs ++ [last] = xs.reverse ++ [x] := by
            cases h_eq
            next h1 h2 => exact h2
          subst h_head
          have h_xs_rev := list_append_cancel_right xs xs.reverse last h_tail
          rw [if_pos rfl]
          rw [ih xs h_len_xs]
          exact h_xs_rev

theorem main_theorem (s : List Char) : isPalindrome s = true ↔ s = s.reverse := by
  unfold isPalindrome
  exact isPalindromeAux_correct s.length s (Nat.le_refl _)
