def ArraySorted (arr : Array Nat) : Prop :=
  ∀ (i j : Nat) (hi : i < arr.size) (hj : j < arr.size), i ≤ j → arr[i] ≤ arr[j]

def binarySearchAux (arr : Array Nat) (target : Nat) (lo hi : Nat) (hhi : hi ≤ arr.size) : Bool :=
  if h : lo < hi then
    let mid := lo + (hi - lo) / 2
    have hmid : mid < arr.size := by omega
    if arr[mid] = target then
      true
    else if arr[mid] < target then
      binarySearchAux arr target (mid + 1) hi hhi
    else
      binarySearchAux arr target lo mid (by omega)
  else
    false
termination_by hi - lo
decreasing_by
  · try simp_wf
    omega
  · try simp_wf
    omega

def binarySearch (arr : Array Nat) (target : Nat) : Bool :=
  binarySearchAux arr target 0 arr.size (Nat.le_refl arr.size)

theorem binarySearchAux_spec (arr : Array Nat) (target : Nat)
    (hsorted : ArraySorted arr) (lo hi : Nat) (hhi : hi ≤ arr.size) :
    binarySearchAux arr target lo hi hhi = true ↔
      ∃ (i : Nat) (h : i < arr.size), lo ≤ i ∧ i < hi ∧ arr[i] = target := by
  unfold binarySearchAux
  split
  · rename_i h
    dsimp only
    split
    · rename_i heq
      constructor
      · intro _
        exact ⟨lo + (hi - lo) / 2, by omega, by omega, by omega, heq⟩
      · intro _
        rfl
    · rename_i heq
      split
      · rename_i hlt
        have ih := binarySearchAux_spec arr target hsorted (lo + (hi - lo) / 2 + 1) hi hhi
        rw [ih]
        constructor
        · intro hex
          match hex with
          | ⟨i, hi_sz, h1, h2, h3⟩ =>
            exact ⟨i, hi_sz, by omega, h2, h3⟩
        · intro hex
          match hex with
          | ⟨i, hi_sz, _, h2, h3⟩ =>
            have hgt : lo + (hi - lo) / 2 + 1 ≤ i := by
              by_cases hle : i ≤ lo + (hi - lo) / 2
              · have hlt_i := Nat.lt_of_le_of_lt (hsorted i (lo + (hi - lo) / 2) hi_sz (by omega) hle) hlt
                omega
              · omega
            exact ⟨i, hi_sz, hgt, h2, h3⟩
      · rename_i hlt
        have ih := binarySearchAux_spec arr target hsorted lo (lo + (hi - lo) / 2) (by omega)
        rw [ih]
        constructor
        · intro hex
          match hex with
          | ⟨i, hi_sz, h1, h2, h3⟩ =>
            exact ⟨i, hi_sz, h1, by omega, h3⟩
        · intro hex
          match hex with
          | ⟨i, hi_sz, h1, _, h3⟩ =>
            have hlt_i : i < lo + (hi - lo) / 2 := by
              by_cases hge : lo + (hi - lo) / 2 ≤ i
              · have hmid_sz : lo + (hi - lo) / 2 < arr.size := by omega
                have hne' : ¬arr[lo + (hi - lo) / 2]'hmid_sz = target := heq
                have hlt' : ¬arr[lo + (hi - lo) / 2]'hmid_sz < target := hlt
                have hgt_t : target < arr[lo + (hi - lo) / 2]'hmid_sz := by omega
                have hgt_i := Nat.lt_of_lt_of_le hgt_t (hsorted (lo + (hi - lo) / 2) i hmid_sz hi_sz hge)
                omega
              · omega
            exact ⟨i, hi_sz, h1, hlt_i, h3⟩
  · rename_i h
    constructor
    · intro hf
      cases hf
    · intro hex
      match hex with
      | ⟨i, _, h1, h2, _⟩ => omega
termination_by hi - lo
decreasing_by
  · try simp_wf
    omega
  · try simp_wf
    omega

theorem main_theorem : ∀ (arr : Array Nat) (target : Nat), ArraySorted arr →
    (binarySearch arr target = true ↔ ∃ (i : Nat) (h : i < arr.size), arr[i] = target) := by
  intro arr target hsorted
  unfold binarySearch
  rw [binarySearchAux_spec arr target hsorted 0 arr.size (Nat.le_refl arr.size)]
  constructor
  · intro hex
    match hex with
    | ⟨i, hi_sz, _, _, h3⟩ =>
      exact ⟨i, hi_sz, h3⟩
  · intro hex
    match hex with
    | ⟨i, hi_sz, h3⟩ =>
      exact ⟨i, hi_sz, Nat.zero_le i, hi_sz, h3⟩
