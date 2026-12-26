inductive Heap where
  | empty : Heap
  | node (val : Nat) (left right : Heap) : Heap

def heapMem (x : Nat) : Heap → Prop
  | Heap.empty => False
  | Heap.node val left right => x = val ∨ heapMem x left ∨ heapMem x right

def leRoot (v : Nat) : Heap → Prop
  | Heap.empty => True
  | Heap.node c _ _ => v ≤ c

def IsMinHeap : Heap → Prop
  | Heap.empty => True
  | Heap.node val left right =>
    leRoot val left ∧ leRoot val right ∧ IsMinHeap left ∧ IsMinHeap right

theorem minHeap_le_of_mem :
    ∀ (h : Heap), IsMinHeap h → ∀ v, leRoot v h → ∀ x, heapMem x h → v ≤ x
  | Heap.empty, _, _, _, _, hx => False.elim hx
  | Heap.node r l ri, And.intro hlr (And.intro hrir (And.intro hlm hrim)), v, hvr, x, hx =>
    match hx with
    | Or.inl hxr => Eq.subst (motive := fun y => v ≤ y) (Eq.symm hxr) hvr
    | Or.inr (Or.inl hxl) =>
      Nat.le_trans hvr (minHeap_le_of_mem l hlm r hlr x hxl)
    | Or.inr (Or.inr hxri) =>
      Nat.le_trans hvr (minHeap_le_of_mem ri hrim r hrir x hxri)

theorem main_theorem :
    ∀ (r : Nat) (l ri : Heap),
      IsMinHeap (Heap.node r l ri) → ∀ x, heapMem x (Heap.node r l ri) → r ≤ x :=
  fun r l ri hm x hx =>
    minHeap_le_of_mem (Heap.node r l ri) hm r (Nat.le_refl r) x hx
