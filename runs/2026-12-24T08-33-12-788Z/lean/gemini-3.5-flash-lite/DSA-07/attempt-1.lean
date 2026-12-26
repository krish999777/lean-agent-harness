def unsnoc (s : List Char) : Option (List Char × Char) :=
  match s with
  | [] => none
  | [x] => some ([], x)
  | x :: xs => match unsnoc xs with
    | none => none
    | some (init, last) => some (x :: init, last)

theorem unsnoc_nil : unsnoc [] = none := rfl

theorem unsnoc_singleton (x : Char) : unsnoc [x] = some ([], x) := rfl

theorem unsnoc_append_singleton (l : List Char) (x : Char) : unsnoc (l ++ [x]) = some (l, x) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    unfold unsnoc
    rw [ih]

theorem unsnoc_eq (s : List Char) (init : List Char) (last : Char) (h : unsnoc s = some (init, last)) : s = init ++ [last] := by
  induction s using List.recOn generalizing init last with
  | nil =>
    unfold unsnoc at h
    contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      unfold unsnoc at h
      cases h
      rfl
    | cons y ys =>
      unfold unsnoc at h
      cases hxs : unsnoc (y :: ys) with
      | none =>
        rw [hxs] at h
        contradiction
      | some p =>
        rcases p with ⟨init', last'⟩
        rw [hxs] at h
        cases h
        have := ih init' last' hxs
        rw [this]
        rfl

theorem unsnoc_eq_none (s : List Char) : unsnoc s = none ↔ s = [] := by
  constructor
  · intro h
    induction s using List.recOn with
    | nil => rfl
    | cons x xs ih =>
      cases xs with
      | nil =>
        unfold unsnoc at h
        contradiction
      | cons y ys =>
        unfold unsnoc at h
        cases hxs : unsnoc (y :: ys) with
        | none =>
          have := ih hxs
          contradiction
        | some p =>
          rcases p with ⟨init, last⟩
          rw [hxs] at h
          contradiction
  · intro h
    subst h
    rfl

theorem reverse_append_singleton (l : List Char) (c : Char) : (l ++ [c]).reverse = c :: l.reverse := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change (xs ++ [c]).reverse ++ [x] = c :: (xs.reverse ++ [x])
    rw [ih]

theorem list_append_cancel_right (a b : List Char) (c : Char) (h : a ++ [c] = b ++ [c]) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys =>
      unfold List.append at h
      cases h
      next h1 h2 =>
        cases h2
  | cons x xs ih =>
    cases b with
    | nil =>
      unfold List.append at h
      cases h
    | cons y ys =>
      unfold List.append at h
      cases h
      next h1 h2 =>
        have : xs = ys := ih ys c h2
        subst this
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
      have h_len : l.length ≤ 0 := h
      cases l with
      | nil => rfl
      | cons x xs =>
        have h_len_succ : (x :: xs).length = (xs.length).succ := rfl
        rw [h_len_succ] at h_len
        contradiction
    subst hl
    rfl
  | succ n ih =>
    unfold isPalindromeAux
    cases h_uns : unsnoc l with
    | none =>
      have hl : l = [] := (unsnoc_eq_none l).mp h_uns
      subst hl
      simp
    | some p =>
      rcases p with ⟨init, last⟩
      have hl : l = init ++ [last] := unsnoc_eq l init last h_uns
      cases init with
      | nil =>
        subst hl
        simp
      | cons x xs =>
        subst hl
        rw [unsnoc_append_singleton]
        have h_len_l : (x :: xs ++ [last]).length ≤ n + 1 := h
        have h_len2 : (x :: xs).length + 1 ≤ n + 1 := by
          have h_app : (x :: xs ++ [last]).length = (x :: xs).length + 1 := List.length_append (x :: xs) [last]
          rw [h_app] at h_len_l
          exact h_len_l
        have h_len3 : (x :: xs).length ≤ n := Nat.le_of_succ_le_succ h_len2
        have h_len4 : xs.length ≤ n := by
          have h_cons : (x :: xs).length = (xs.length).succ := rfl
          rw [h_cons] at h_len3
          exact Nat.le_of_succ_le_succ h_len3
        rw [ih xs h_len4]
        constructor
        · intro h_and
          rcases h_and with ⟨h_xl, h_rev⟩
          subst h_xl
          rw [reverse_append_singleton]
          rw [List.reverse_cons, h_rev]
        · intro h_eq
          constructor
          · have h_rev_eq : (x :: xs) ++ [last] = (((x :: xs) ++ [last]).reverse) := h_eq
            rw [reverse_append_singleton] at h_rev_eq
            cases h_rev_eq
            rfl
          · have h_rev_eq : (x :: xs) ++ [last] = (((x :: xs) ++ [last]).reverse) := h_eq
            rw [reverse_append_singleton] at h_rev_eq
            cases h_rev_eq
            next h_head h_tail =>
              rw [List.reverse_cons] at h_tail
              have h_cancel := list_append_cancel_right (x :: xs) (xs.reverse) last h_tail
              cases h_cancel
              rfl

theorem main_theorem (s : List Char) : isPalindrome s = true ↔ s = s.reverse := by
  unfold isPalindrome
  exact isPalindromeAux_correct s.length s (Nat.le_refl _)
