inductive Heap where
  | empty : Heap
  | node (val : Nat) (left right : Heap) : Heap

def heapMem (x : Nat) : Heap → Prop
  | Heap.empty => False
  | Heap.node v l r => x = v ∨ heapMem x l ∨ heapMem x r

def IsMinHeap : Heap → Prop
  | Heap.empty => True
  | Heap.node v l r =>
    (match l with
     | Heap.empty => True
     | Heap.node lv _ _ => v ≤ lv) ∧
    (match r with
     | Heap.empty => True
     | Heap.node rv _ _ => v ≤ rv) ∧
    IsMinHeap l ∧ IsMinHeap r

def minHeap_le_mem (h : Heap) (ih : IsMinHeap h) (x : Nat) (hx : heapMem x h) :
    ∀ (r : Nat) (l ri : Heap), h = Heap.node r l ri → r ≤ x := by
  intro r l ri heq
  cases heq
  have hl := ih.1
  have hr := ih.2.1
  have hls := ih.2.2.1
  have hrs := ih.2.2.2
  cases hx with
  | inl h_eq =>
    rw [h_eq]
    exact Nat.le_refl r
  | inr h_rest =>
    cases h_rest with
    | inl h_l =>
      match l with
      |
        Heap.empty =>
        cases h_l
      | Heap.node lv ll lr =>
        have h_ih := minHeap_le_mem (Heap.node lv ll lr) hls x h_l lv ll lr rfl
        exact Nat.le_trans hl h_ih
    | inr h_r =>
      match ri with
      |
        Heap.empty =>
        cases h_r
      | Heap.node rv rl rr =>
        have h_ih := minHeap_le_mem (Heap.node rv rl rr) hrs x h_r rv rl rr rfl
        exact Nat.le_trans hr h_ih

theorem main_theorem (r : Nat) (l ri : Heap) (h : IsMinHeap (Heap.node r l ri)) (x : Nat) (hx : heapMem x (Heap.node r l ri)) : r ≤ x :=
  minHeap_le_mem (Heap.node r l ri) h x hx r l ri rfl
