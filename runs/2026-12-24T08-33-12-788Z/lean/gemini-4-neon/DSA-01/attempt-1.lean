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
  (try simp_wf) <;> omega

def binarySearch (arr : Array Nat) (target : Nat) : Bool :=
  binarySearchAux arr target 0 arr.size (Nat.le_refl arr.size)

theorem binarySearchAux_spec (arr : Array Nat) (target : Nat)
    (hsorted : ArraySorted arr) (lo hi : Nat) (hhi : hi ≤ arr.size) :
    binarySearchAux arr target lo hi hhi = true ↔
      ∃ (i : Nat) (h : i < arr.size), lo ≤ i ∧ i < hi ∧ arr[i] = target := by
  unfold binarySearchAux
  by_cases h : lo < hi
  · rw [dif_pos h]
    let mid := lo + (hi - lo) / 2
    have hmid_ge : lo ≤ mid := by omega
    have hmid_lt : mid < hi := by omega
    have hmid_sz : mid < arr.size := by omega
    have hmid_le : mid ≤ arr.size := by omega
    change (if arr[mid] = target then true
            else if arr[mid] < target then binarySearchAux arr target (mid + 1) hi hhi
            else binarySearchAux arr target lo mid hmid_le) = true ↔ _
    by_cases heq : arr[mid] = target
    · rw [if_pos heq]
      constructor
      · intro _
        exact ⟨mid, hmid_sz, hmid_ge, hmid_lt, heq⟩
      · intro _
        rfl
    · rw [if_neg heq]
      by_cases hlt : arr[mid] < target
      · rw [if_pos hlt]
        have ih := binarySearchAux_spec arr target hsorted (mid + 1) hi hhi
        rw [ih]
        constructor
        · intro hex
          match hex with
          | ⟨i, hi_sz, h1, h2, h3⟩ =>
            exact ⟨i, hi_sz, by omega, h2, h3⟩
        · intro hex
          match hex with
          | ⟨i, hi_sz, _, h2, h3⟩ =>
            have hgt : mid + 1 ≤ i := by
              by_cases hle : i ≤ mid
              · have hle_val := hsorted i mid hi_sz hmid_sz hle
                omega
              · omega
            exact ⟨i, hi_sz, hgt, h2, h3⟩
      · rw [if_neg hlt]
        have ih := binarySearchAux_spec arr target hsorted lo mid hmid_le
        rw [ih]
        constructor
        · intro hex
          match hex with
          | ⟨i, hi_sz, h1, h2, h3⟩ =>
            exact ⟨i, hi_sz, h1, by omega, h3⟩
        · intro hex
          match hex with
          | ⟨i, hi_sz, h1, _, h3⟩ =>
            have hlt_i : i < mid := by
              by_cases hge : mid ≤ i
              · have hle_val := hsorted mid i hmid_sz hi_sz hge
                omega
              · omega
            exact ⟨i, hi_sz, h1, hlt_i, h3⟩
  · rw [dif_neg h]
    constructor
    · intro hf
      cases hf
    · intro hex
      match hex with
      | ⟨i, _, h1, h2, _⟩ => omega
termination_by hi - lo
decreasing_by
  (try simp_wf) <;> omega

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
