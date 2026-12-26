inductive MinStack where
  | nil : MinStack
  | cons (val : Nat) (minVal : Nat) (rest : MinStack) : MinStack

def empty : MinStack :=
  MinStack.nil

def push (x : Nat) : MinStack → MinStack
  | MinStack.nil => MinStack.cons x x MinStack.nil
  | MinStack.cons v m rest =>
    MinStack.cons x (if x ≤ m then x else m) (MinStack.cons v m rest)

def pop : MinStack → Option (Nat × MinStack)
  | MinStack.nil => none
  | MinStack.cons v _ rest => some (v, rest)

def getMin : MinStack → Option Nat
  | MinStack.nil => none
  | MinStack.cons _ m _ => some m

def toList : MinStack → List Nat
  | MinStack.nil => []
  | MinStack.cons v _ rest => v :: toList rest

def ValidMinStack : MinStack → Prop
  | MinStack.nil => True
  | MinStack.cons v m rest =>
    ValidMinStack rest ∧
    match getMin rest with
    | none => m = v
    | some m' => m = if v ≤ m' then v else m'

private theorem nat_le_total : ∀ a b : Nat, a ≤ b ∨ b ≤ a
  | 0, _ => Or.inl (Nat.zero_le _)
  | _, 0 => Or.inr (Nat.zero_le _)
  | a + 1, b + 1 =>
    match nat_le_total a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

private theorem mem_cons_self {α : Type} (a : α) (l : List α) : a ∈ a :: l :=
  List.Mem.head l

private theorem mem_cons_tail {α : Type} {a : α} (b : α) {l : List α} (h : a ∈ l) : a ∈ b :: l :=
  List.Mem.tail b h

private theorem mem_nil_elim {α : Type} {y : α} (h : y ∈ ([] : List α)) : False :=
  nomatch (h : List.Mem y [])

private theorem mem_cons_elim {α : Type} {y v : α} {l : List α} (h : y ∈ v :: l) : y = v ∨ y ∈ l :=
  match (h : List.Mem y (v :: l)) with
  | List.Mem.head _ => Or.inl rfl
  | List.Mem.tail _ h' => Or.inr h'

theorem valid_empty : ValidMinStack empty := by
  trivial

theorem valid_push : ∀ s x, ValidMinStack s → ValidMinStack (push x s) := by
  intro s x hs
  cases s with
  | nil =>
    exact ⟨trivial, rfl⟩
  | cons v m rest =>
    exact ⟨hs, rfl⟩

theorem getMin_none_iff : ∀ s, ValidMinStack s → (getMin s = none ↔ toList s = []) := by
  intro s _
  cases s with
  | nil =>
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons v m rest =>
    exact ⟨fun h => nomatch h, fun h => nomatch h⟩

theorem getMin_some_spec :
    ∀ s m, ValidMinStack s → getMin s = some m → m ∈ toList s ∧ ∀ y ∈ toList s, m ≤ y := by
  intro s
  induction s with
  | nil =>
    intro m _ hget
    exact nomatch hget
  | cons v m' rest ih =>
    intro m hvalid hget
    have hmeq : m' = m := Option.some.inj hget
    rw [← hmeq]
    have hrest : ValidMinStack rest := hvalid.1
    cases rest with
    | nil =>
      have hmv : m' = v := hvalid.2
      rw [hmv]
      constructor
      · exact mem_cons_self v []
      · intro y hy
        change y ∈ v :: [] at hy
        cases mem_cons_elim hy with
        | inl h =>
          rw [h]
          exact Nat.le_refl v
        | inr h =>
          exact False.elim (mem_nil_elim h)
    | cons v0 m0 rest0 =>
      have hmdef : m' = if v ≤ m0 then v else m0 := hvalid.2
      have hsub := ih m0 hrest rfl
      have hm0_mem : m0 ∈ toList (MinStack.cons v0 m0 rest0) := hsub.1
      have hm0_le : ∀ y ∈ toList (MinStack.cons v0 m0 rest0), m0 ≤ y := hsub.2
      cases (inferInstance : Decidable (v ≤ m0)) with
      | isTrue hle =>
        have hmv : m' = v := by
          rw [hmdef, if_pos hle]
        rw [hmv]
        constructor
        · exact mem_cons_self v (toList (MinStack.cons v0 m0 rest0))
        · intro y hy
          change y ∈ v :: toList (MinStack.cons v0 m0 rest0) at hy
          cases mem_cons_elim hy with
          | inl h =>
            rw [h]
            exact Nat.le_refl v
          | inr h =>
            exact Nat.le_trans hle (hm0_le y h)
      | isFalse hle =>
        have hmv : m' = m0 := by
          rw [hmdef, if_neg hle]
        have hm0_le_v : m0 ≤ v :=
          match nat_le_total v m0 with
          | Or.inl h => absurd h hle
          | Or.inr h => h
        rw [hmv]
        constructor
        · exact mem_cons_tail v hm0_mem
        · intro y hy
          change y ∈ v :: toList (MinStack.cons v0 m0 rest0) at hy
          cases mem_cons_elim hy with
          | inl h =>
            rw [h]
            exact hm0_le_v
          | inr h =>
            exact hm0_le y h

theorem main_theorem :
    ValidMinStack empty ∧
    (∀ s x, ValidMinStack s → ValidMinStack (push x s)) ∧
    (∀ s, ValidMinStack s → (getMin s = none ↔ toList s = [])) ∧
    (∀ s m, ValidMinStack s → getMin s = some m → m ∈ toList s ∧ ∀ y ∈ toList s, m ≤ y) :=
  ⟨valid_empty, valid_push, getMin_none_iff, getMin_some_spec⟩
