inductive Heap where
  | empty : Heap
  | node : Nat → Heap → Heap → Heap

def heapMem (x : Nat) : Heap → Prop
  | Heap.empty => False
  | Heap.node v l r => v = x ∨ heapMem x l ∨ heapMem x r

def IsMinHeap : Heap → Prop
  | Heap.empty => True
  | Heap.node v l r => (∀ y, heapMem y l → v ≤ y) ∧ (∀ y, heapMem y r → v ≤ y) ∧ IsMinHeap l ∧ IsMinHeap r

def heapInsert (x : Nat) : Heap → Heap
  | Heap.empty => Heap.node x Heap.empty Heap.empty
  | Heap.node v l r =>
    if x < v then
      Heap.node x (heapInsert v r) l
    else
      Heap.node v (heapInsert x r) l

theorem main_theorem (x : Nat) (h : Heap) :
    IsMinHeap h → IsMinHeap (heapInsert x h) ∧ ∀ v, heapMem v (heapInsert x h) ↔ v = x ∨ heapMem v h := by
  induction h generalizing x with
  | empty =>
    intro _
    constructor
    · constructor
      · intro y h_mem; cases h_mem
      · constructor
        · intro y h_mem; cases h_mem
        · constructor <;> trivial
    · intro v
      dsimp [heapInsert, heapMem]
      constructor
      · intro h_mem
        cases h_mem with
        | inl h1 => left; exact h1.symm
        | inr h2 =>
          cases h2 with
          | inl h3 => contradiction
          | inr h4 => contradiction
      · intro h_or
        cases h_or with
        | inl h1 => left; exact h1.symm
        | inr h2 => contradiction
  | node v l r ih_l ih_r =>
    intro h_min
    dsimp [heapInsert]
    split
    · have h_min_l := h_min.1
      have h_min_r := h_min.2.1
      have h_min_l_heap := h_min.2.2.1
      have h_min_r_heap := h_min.2.2.2
      have ih := ih_r v h_min_r_heap
      constructor
      · constructor
        · intro y h_mem_ins
          have h_iff := ih.2 y
          rw [h_iff] at h_mem_ins
          cases h_mem_ins with
          | inl h_eq =>
            rw [h_eq]
            omega
          | inr h_mem_r =>
            have h_v_le_y := h_min_r y h_mem_r
            omega
        · constructor
          · intro y h_mem_l
            have h_v_le_y := h_min_l y h_mem_l
            omega
          · constructor
            · exact ih.1
            · exact h_min_l_heap
      · intro w
        dsimp [heapMem]
        have ih_w := ih.2 w
        constructor
        · intro h_mem_ins
          cases h_mem_ins with
          | inl h1 =>
            right; left; exact h1.symm
          | inr h2 =>
            cases h2 with
            | inl h3 =>
              rw [ih_w] at h3
              cases h3 with
              | inl h_wv =>
                left; exact h_wv.symm
              | inr h_wr =>
                right; right; right; exact h_wr
            | inr h4 =>
              right; right; left; exact h4
        · intro h_or
          cases h_or with
          | inl h1 =>
            right; left; rw [ih_w]; left; exact h1.symm
          | inr h2 =>
            cases h2 with
            | inl h3 =>
              left; exact h3
            | inr h2' =>
              cases h2' with
              | inl h_l =>
                right; right; left; exact h_l
              | inr h_r =>
                right; left; rw [ih_w]; right; exact h_r
    · have h_min_l := h_min.1
      have h_min_r := h_min.2.1
      have h_min_l_heap := h_min.2.2.1
      have h_min_r_heap := h_min.2.2.2
      have ih := ih_r x h_min_r_heap
      constructor
      · constructor
        · intro y h_mem_l
          exact h_min_l y h_mem_l
        · constructor
          · intro y h_mem_ins
            have h_iff := ih.2 y
            rw [h_iff] at h_mem_ins
            cases h_mem_ins with
            | inl h_eq =>
              rw [h_eq]
              omega
            | inr h_mem_r =>
              exact h_min_r y h_mem_r
          · constructor
            · exact h_min_l_heap
            · exact ih.1
      · intro w
        dsimp [heapMem]
        have ih_w := ih.2 w
        constructor
        · intro h_mem_ins
          cases h_mem_ins with
          | inl h1 =>
            left; exact h1.symm
          | inr h2 =>
            cases h2 with
            | inl h3 =>
              rw [ih_w] at h3
              cases h3 with
              | inl h_xw =>
                right; left; exact h_xw.symm
              | inr h_wr =>
                right; right; right; exact h_wr
            | inr h4 =>
              right; right; left; exact h4
        · intro h_or
          cases h_or with
          | inl h1 =>
            left; exact h1.symm
          | inr h2 =>
            cases h2 with
            | inl h3 =>
              right; left; rw [ih_w]; left; exact h3.symm
            | inr h2' =>
              cases h2' with
              | inl h_l =>
                right; right; left; exact h_l
              | inr h_r =>
                right; left; rw [ih_w]; right; exact h_r
