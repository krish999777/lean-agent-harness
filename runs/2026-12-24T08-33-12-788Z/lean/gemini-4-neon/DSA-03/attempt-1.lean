inductive Heap where
  | empty : Heap
  | node (val : Nat) (left right : Heap) : Heap

def heapMem (x : Nat) : Heap → Prop
  | Heap.empty => False
  | Heap.node v l r => x = v ∨ heapMem x l ∨ heapMem x r

def IsMinHeap : Heap → Prop
  | Heap.empty => True
  | Heap.node v l r =>
      (∀ u, heapMem u l → v ≤ u) ∧
      (∀ u, heapMem u r → v ≤ u) ∧
      IsMinHeap l ∧
      IsMinHeap r

def heapInsert (x : Nat) : Heap → Heap
  | Heap.empty => Heap.node x Heap.empty Heap.empty
  | Heap.node v l r =>
      if x ≤ v then
        Heap.node x r (heapInsert v l)
      else
        Heap.node v r (heapInsert x l)

private theorem nat_le_total (a b : Nat) : a ≤ b ∨ b ≤ a := by
  induction a generalizing b with
  | zero => exact Or.inl (Nat.zero_le b)
  | succ a ih =>
    cases b with
    | zero => exact Or.inr (Nat.zero_le (Nat.succ a))
    | succ b =>
      cases ih b with
      | inl h => exact Or.inl (Nat.succ_le_succ h)
      | inr h => exact Or.inr (Nat.succ_le_succ h)

private theorem nat_le_of_not_le {a b : Nat} (h : ¬ a ≤ b) : b ≤ a :=
  match nat_le_total a b with
  | Or.inl hab => False.elim (h hab)
  | Or.inr hba => hba

theorem heapMem_insert (x : Nat) (h : Heap) :
    ∀ v, heapMem v (heapInsert x h) ↔ v = x ∨ heapMem v h := by
  induction h generalizing x with
  | empty =>
    intro v
    dsimp only [heapInsert, heapMem]
    constructor
    · intro hv
      cases hv with
      | inl hEq => exact Or.inl hEq
      | inr hRest =>
        cases hRest with
        | inl hFalse => exact False.elim hFalse
        | inr hFalse => exact False.elim hFalse
    · intro hv
      cases hv with
      | inl hEq => exact Or.inl hEq
      | inr hFalse => exact False.elim hFalse
  | node w l r ihl _ihr =>
    intro v
    dsimp only [heapInsert]
    cases (inferInstance : Decidable (x ≤ w)) with
    | isTrue hxw =>
      rw [if_pos hxw]
      dsimp only [heapMem]
      rw [ihl w v]
      constructor
      · intro hv
        cases hv with
        | inl hvx => exact Or.inl hvx
        | inr hRest =>
          cases hRest with
          | inl hvr => exact Or.inr (Or.inr (Or.inr hvr))
          | inr hIns =>
            cases hIns with
            | inl hvw => exact Or.inr (Or.inl hvw)
            | inr hvl => exact Or.inr (Or.inr (Or.inl hvl))
      · intro hv
        cases hv with
        | inl hvx => exact Or.inl hvx
        | inr hRest =>
          cases hRest with
          | inl hvw => exact Or.inr (Or.inr (Or.inl hvw))
          | inr hLR =>
            cases hLR with
            | inl hvl => exact Or.inr (Or.inr (Or.inr hvl))
            | inr hvr => exact Or.inr (Or.inl hvr)
    | isFalse hxw =>
      rw [if_neg hxw]
      dsimp only [heapMem]
      rw [ihl x v]
      constructor
      · intro hv
        cases hv with
        | inl hvw => exact Or.inr (Or.inl hvw)
        | inr hRest =>
          cases hRest with
          | inl hvr => exact Or.inr (Or.inr (Or.inr hvr))
          | inr hIns =>
            cases hIns with
            | inl hvx => exact Or.inl hvx
            | inr hvl => exact Or.inr (Or.inr (Or.inl hvl))
      · intro hv
        cases hv with
        | inl hvx => exact Or.inr (Or.inr (Or.inl hvx))
        | inr hRest =>
          cases hRest with
          | inl hvw => exact Or.inl hvw
          | inr hLR =>
            cases hLR with
            | inl hvl => exact Or.inr (Or.inr (Or.inr hvl))
            | inr hvr => exact Or.inr (Or.inl hvr)

theorem isMinHeap_insert (x : Nat) (h : Heap) :
    IsMinHeap h → IsMinHeap (heapInsert x h) := by
  induction h generalizing x with
  | empty =>
    intro _
    dsimp only [heapInsert, IsMinHeap, heapMem]
    refine ⟨?_, ?_, True.intro, True.intro⟩
    · intro u hu
      exact False.elim hu
    · intro u hu
      exact False.elim hu
  | node w l r ihl _ihr =>
    intro hmin
    dsimp only [IsMinHeap] at hmin
    have hwl : ∀ u, heapMem u l → w ≤ u := hmin.1
    have hwr : ∀ u, heapMem u r → w ≤ u := hmin.2.1
    have hml : IsMinHeap l := hmin.2.2.1
    have hmr : IsMinHeap r := hmin.2.2.2
    dsimp only [heapInsert]
    cases (inferInstance : Decidable (x ≤ w)) with
    | isTrue hxw =>
      rw [if_pos hxw]
      dsimp only [IsMinHeap]
      refine ⟨?_, ?_, hmr, ihl w hml⟩
      · intro u hu
        exact Nat.le_trans hxw (hwr u hu)
      · intro u hu
        have hu' : u = w ∨ heapMem u l := (heapMem_insert w l u).mp hu
        cases hu' with
        | inl huw =>
          rw [huw]
          exact hxw
        | inr hul =>
          exact Nat.le_trans hxw (hwl u hul)
    | isFalse hxw =>
      have hwx : w ≤ x := nat_le_of_not_le hxw
      rw [if_neg hxw]
      dsimp only [IsMinHeap]
      refine ⟨hwr, ?_, hmr, ihl x hml⟩
      · intro u hu
        have hu' : u = x ∨ heapMem u l := (heapMem_insert x l u).mp hu
        cases hu' with
        | inl hux =>
          rw [hux]
          exact hwx
        | inr hul =>
          exact hwl u hul

theorem main_theorem :
    ∀ (x : Nat) (h : Heap),
      IsMinHeap h →
      IsMinHeap (heapInsert x h) ∧
        ∀ v, heapMem v (heapInsert x h) ↔ v = x ∨ heapMem v h :=
  fun x h hmin => ⟨isMinHeap_insert x h hmin, heapMem_insert x h⟩
