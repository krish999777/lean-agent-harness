inductive NotIn (x : Nat) : List Nat → Prop where
  | nil : NotIn x []
  | cons {y : Nat} {ys : List Nat} (h : x ≠ y) (hn : NotIn x ys) : NotIn x (y :: ys)

inductive NoDup : List Nat → Prop where
  | nil : NoDup []
  | cons {x : Nat} {xs : List Nat} (h : NotIn x xs) (hxs : NoDup xs) : NoDup (x :: xs)

inductive StrictlySorted : List Nat → Prop where
  | nil : StrictlySorted []
  | single (x : Nat) : StrictlySorted (x :: [])
  | cons {x y : Nat} {xs : List Nat} (h : x < y) (hxs : StrictlySorted (y :: xs)) : StrictlySorted (x :: y :: xs)

lemma not_in_of_lt_sorted {x y : Nat} {ys : List Nat} (h : x < y) (hs : StrictlySorted (y :: ys)) : NotIn x (y :: ys) := by
  induction hs generalizing x y ys
  · contradiction
  · intro z
    constructor
    · intro heq
      subst heq
      omega
    · exact NotIn.nil
  · intro z w zs hz hzs ih
    constructor
    · intro heq
      subst heq
      omega
    · apply ih (x := x) (y := w) (ys := zs)
      · omega
      · exact hzs

theorem main_theorem (xs : List Nat) (hs : StrictlySorted xs) : NoDup xs := by
  induction hs with
  | nil => exact NoDup.nil
  | single x =>
    constructor
    · exact NotIn.nil
    · exact NoDup.nil
  | cons x y tail h_lt hs_tail ih =>
    constructor
    · exact not_in_of_lt_sorted h_lt hs_tail
    · exact ih
