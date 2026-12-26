inductive StrictlySorted : List Nat → Prop where
  | nil : StrictlySorted []
  | single (x : Nat) : StrictlySorted [x]
  | cons {x y : Nat} {xs : List Nat} : x < y → StrictlySorted (y :: xs) → StrictlySorted (x :: y :: xs)

inductive NoDup : List Nat → Prop where
  | nil : NoDup []
  | cons {x : Nat} {xs : List Nat} : x ∉ xs → NoDup xs → NoDup (x :: xs)

private theorem mem_nil_false {a : Nat} (h : a ∈ ([] : List Nat)) : False := by
  have h' : List.Mem a [] := h
  cases h'

private theorem mem_cons_elim {a b : Nat} {l : List Nat} (h : a ∈ b :: l) : a = b ∨ a ∈ l := by
  have h' : List.Mem a (b :: l) := h
  cases h'
  · exact Or.inl rfl
  · apply Or.inr
    assumption

theorem lt_of_strictlySorted_mem : ∀ (x : Nat) (xs : List Nat),
    StrictlySorted (x :: xs) → ∀ (z : Nat), z ∈ xs → x < z
  | _, [], _, _, hz => False.elim (mem_nil_false hz)
  | _, y :: ys, StrictlySorted.cons hxy hsy, z, hz =>
    match mem_cons_elim hz with
    | Or.inl hzy => by rw [hzy]; exact hxy
    | Or.inr hzys => Nat.lt_trans hxy (lt_of_strictlySorted_mem y ys hsy z hzys)

theorem not_mem_of_strictlySorted {x : Nat} {xs : List Nat}
    (hs : StrictlySorted (x :: xs)) : x ∉ xs :=
  fun hx => Nat.lt_irrefl x (lt_of_strictlySorted_mem x xs hs x hx)

theorem main_theorem : ∀ (xs : List Nat), StrictlySorted xs → NoDup xs
  | [], StrictlySorted.nil => NoDup.nil
  | [_], StrictlySorted.single _ => NoDup.cons mem_nil_false NoDup.nil
  | _ :: y :: ys, StrictlySorted.cons hxy hsy =>
    NoDup.cons (not_mem_of_strictlySorted (StrictlySorted.cons hxy hsy)) (main_theorem (y :: ys) hsy)
