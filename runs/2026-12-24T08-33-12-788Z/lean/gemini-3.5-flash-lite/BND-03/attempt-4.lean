inductive NotIn (x : Nat) : List Nat → Prop where
  | nil : NotIn x []
  | cons {y : Nat} {ys : List Nat} (h : x ≠ y) (hn : NotIn x ys) : NotIn x (y :: ys)

inductive NoDup : List Nat → Prop where
  | nil : NoDup []
  | cons {x : Nat} {xs : List Nat} (h : NotIn x xs) (hxs : NoDup xs) : NoDup (x :: xs)

inductive StrictlySorted : List Nat → Prop where
  | nil : StrictlySorted []
  | single (x : Nat) : StrictlySorted [x]
  | cons {x y : Nat} {xs : List Nat} (h : x < y) (hxs : StrictlySorted (y :: xs)) : StrictlySorted (x :: y :: xs)

lemma not_in_of_sorted (x : Nat) {y : Nat} {ys : List Nat} (h : x < y) (hs : StrictlySorted (y :: ys)) : NotIn x (y :: ys) := by
  induction hs with
  | nil => contradiction
  | single z =>
    constructor
    · intro heq
      subst heq
      omega
    · exact NotIn.nil
  | cons hz hzs ih =>
    constructor
    · intro heq
      subst heq
      omega
    · apply ih
      omega

theorem main_theorem (xs : List Nat) (hs : StrictlySorted xs) : NoDup xs := by
  induction hs with
  | nil => exact NoDup.nil
  | single x =>
    constructor
    · exact NotIn.nil
    · exact NotIn.nil
  | cons hz hzs ih =>
    constructor
    · exact not_in_of_sorted x hz hzs
    · exact ih
