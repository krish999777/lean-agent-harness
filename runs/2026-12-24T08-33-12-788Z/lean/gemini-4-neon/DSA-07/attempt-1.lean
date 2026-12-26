def splitLast {α : Type} : List α → Option (List α × α)
  | [] => none
  | x :: xs =>
    match splitLast xs with
    | none => some ([], x)
    | some (init, last) => some (x :: init, last)

def isPalindromeFuel : Nat → List Char → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | n + 1, a :: xs =>
    match splitLast xs with
    | none => true
    | some (mid, b) =>
      if a = b then isPalindromeFuel n mid else false

def isPalindrome (s : List Char) : Bool :=
  isPalindromeFuel s.length s

private theorem splitLast_eq_none {α : Type} :
    ∀ {xs : List α}, splitLast xs = none → xs = []
  | [], _ => rfl
  | x :: xs, h => by
    simp only [splitLast] at h
    revert h
    cases splitLast xs with
    | none =>
      intro h
      dsimp only at h
      cases h
    | some p =>
      cases p with
      | mk init last =>
        intro h
        dsimp only at h
        cases h

private theorem splitLast_eq_some {α : Type} :
    ∀ {xs init : List α} {last : α},
      splitLast xs = some (init, last) → xs = init ++ [last]
  | [], _, _, h => by cases h
  | x :: xs, init, last, h => by
    simp only [splitLast] at h
    revert h
    cases hxs : splitLast xs with
    | none =>
      intro h
      dsimp only at h
      injection h with hpair
      injection hpair with h1 h2
      subst h1
      subst h2
      have hnil := splitLast_eq_none hxs
      subst hnil
      rfl
    | some p =>
      cases p with
      | mk init' last' =>
        intro h
        dsimp only at h
        injection h with hpair
        injection hpair with h1 h2
        subst h1
        subst h2
        have ih := splitLast_eq_some hxs
        rw [ih]
        rfl

private theorem splitLast_length {α : Type} :
    ∀ {xs init : List α} {last : α},
      splitLast xs = some (init, last) → xs.length = init.length + 1
  | [], _, _, h => by cases h
  | x :: xs, init, last, h => by
    simp only [splitLast] at h
    revert h
    cases hxs : splitLast xs with
    | none =>
      intro h
      dsimp only at h
      injection h with hpair
      injection hpair with h1 h2
      subst h1
      subst h2
      have hnil := splitLast_eq_none hxs
      subst hnil
      rw [List.length_cons, List.length_nil]
    | some p =>
      cases p with
      | mk init' last' =>
        intro h
        dsimp only at h
        injection h with hpair
        injection hpair with h1 h2
        subst h1
        subst h2
        have ih := splitLast_length hxs
        rw [List.length_cons, List.length_cons, ih]

private theorem append_singleton_ne_nil {α : Type} (ys : List α) (x : α) :
    ys ++ [x] ≠ [] := by
  cases ys with
  | nil => intro h; cases h
  | cons _ _ => intro h; cases h

private theorem append_singleton_inj {α : Type} :
    ∀ {l1 l2 : List α} {x : α}, l1 ++ [x] = l2 ++ [x] → l1 = l2
  | [], [], _, _ => rfl
  | [], _ :: ys, x, h => by
    injection h with _ htail
    exact False.elim (append_singleton_ne_nil ys x htail.symm)
  | _ :: xs, [], x, h => by
    injection h with _ htail
    exact False.elim (append_singleton_ne_nil xs x htail)
  | a :: xs, b :: ys, x, h => by
    injection h with hab htail
    subst hab
    have hxy := append_singleton_inj htail
    rw [hxy]

private theorem my_append_nil {α : Type} : ∀ (l : List α), l ++ [] = l
  | [] => rfl
  | a :: l => congrArg (List.cons a) (my_append_nil l)

private theorem my_append_assoc {α : Type} :
    ∀ (l1 l2 l3 : List α), (l1 ++ l2) ++ l3 = l1 ++ (l2 ++ l3)
  | [], _, _ => rfl
  | a :: l1, l2, l3 => congrArg (List.cons a) (my_append_assoc l1 l2 l3)

private theorem my_reverseAux_eq_append {α : Type} :
    ∀ (l r : List α), List.reverseAux l r = List.reverseAux l [] ++ r
  | [], _ => rfl
  | a :: l, r => by
    simp only [List.reverseAux]
    rw [my_reverseAux_eq_append l (a :: r), my_reverseAux_eq_append l [a], my_append_assoc]
    rfl

private theorem my_reverse_cons {α : Type} (a : α) (l : List α) :
    (a :: l).reverse = l.reverse ++ [a] :=
  my_reverseAux_eq_append l [a]

private theorem my_reverse_append {α : Type} :
    ∀ (l1 l2 : List α), (l1 ++ l2).reverse = l2.reverse ++ l1.reverse
  | [], l2 => (my_append_nil l2.reverse).symm
  | a :: l1, l2 => by
    show (a :: (l1 ++ l2)).reverse = l2.reverse ++ (a :: l1).reverse
    rw [my_reverse_cons, my_reverse_cons, my_reverse_append l1 l2, my_append_assoc]

private theorem reverse_cons_append_singleton {α : Type} (a b : α) (mid : List α) :
    (a :: (mid ++ [b])).reverse = b :: (mid.reverse ++ [a]) := by
  rw [my_reverse_cons, my_reverse_append]
  rfl

private theorem isPalindromeFuel_iff :
    ∀ (n : Nat) (s : List Char), s.length ≤ n →
      (isPalindromeFuel n s = true ↔ s = s.reverse)
  | 0, s, hlen => by
    cases s with
    | nil =>
      constructor
      · intro _; rfl
      · intro _; rfl
    | cons a xs =>
      rw [List.length_cons] at hlen
      cases hlen
  | n + 1, [], _ => by
    constructor
    · intro _; rfl
    · intro _; rfl
  | n + 1, a :: xs, hlen => by
    simp only [isPalindromeFuel]
    cases hxs : splitLast xs with
    | none =>
      dsimp only
      have hnil := splitLast_eq_none hxs
      subst hnil
      constructor
      · intro _; rfl
      · intro _; rfl
    | some p =>
      cases p with
      | mk mid b =>
        dsimp only
        have heq := splitLast_eq_some hxs
        have hmidlen : mid.length ≤ n := by
          have hxslen := splitLast_length hxs
          rw [List.length_cons, hxslen] at hlen
          exact Nat.le_trans (Nat.le_succ mid.length) (Nat.le_of_succ_le_succ hlen)
        have ih := isPalindromeFuel_iff n mid hmidlen
        rw [heq, reverse_cons_append_singleton]
        cases decEq a b with
        | isTrue hab =>
          rw [if_pos hab]
          subst hab
          constructor
          · intro hmid
            have hm := ih.mp hmid
            rw [← hm]
          · intro hlist
            injection hlist with _ htail
            have hm := append_singleton_inj htail
            exact ih.mpr hm
        | isFalse hnab =>
          rw [if_neg hnab]
          constructor
          · intro hf
            cases hf
          · intro hlist
            injection hlist with hab _
            exact False.elim (hnab hab)

theorem main_theorem : ∀ (s : List Char), isPalindrome s = true ↔ s = s.reverse := by
  intro s
  exact isPalindromeFuel_iff s.length s (Nat.le_refl s.length)
