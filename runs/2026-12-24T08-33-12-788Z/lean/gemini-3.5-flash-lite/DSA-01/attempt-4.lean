def ArraySorted (arr : Array Nat) : Prop :=
  ∀ (i j : Nat) (hi : i < arr.size) (hj : j < arr.size), i ≤ j → arr[i] ≤ arr[j]

def binarySearchAux (arr : Array Nat) (target : Nat) (low high : Nat) (h_bound : high ≤ arr.size) (fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | f + 1 =>
    if h : low < high then
      let mid := low + (high - low) / 2
      if h_mid : mid < arr.size then
        let val := arr[mid]
        if h_eq : val = target then
          true
        else if h_lt : target < val then
          binarySearchAux arr target low mid (by omega) f
        else
          binarySearchAux arr target (mid + 1) high h_bound f
      else
        false
    else
      false

def binarySearch (arr : Array Nat) (target : Nat) : Bool :=
  binarySearchAux arr target 0 arr.size (by omega) (arr.size + 1)

lemma binarySearchAux_sound (arr : Array Nat) (target : Nat) (low high : Nat) (h_bound : high ≤ arr.size)
    (fuel : Nat) (h_res : binarySearchAux arr target low high h_bound fuel = true) :
    ∃ (i : Nat) (h : i < arr.size), low ≤ i ∧ i < high ∧ arr[i] = target := by
  induction fuel generalizing arr target low high h_bound with
  | zero =>
    dsimp [binarySearchAux] at h_res
    contradiction
  | succ f ih =>
    dsimp [binarySearchAux] at h_res
    split at h_res
    · rename_i h_lt
      let mid := low + (high - low) / 2
      split at h_res
      · rename_i h_mid
        split at h_res
        · rename_i h_eq
          refine ⟨mid, h_mid, ?_, ?_, h_eq.symm⟩
          · omega
          · omega
        · rename_i h_ne
          split at h_res
          · rename_i h_lt_val
            obtain ⟨i, hi, h_l, h_m, h_arr⟩ := ih arr target low mid (by omega) h_res
            refine ⟨i, hi, h_l, ?_, h_arr⟩
            omega
          · rename_i h_ge_val
            obtain ⟨i, hi, h_m, h_h, h_arr⟩ := ih arr target (mid + 1) high h_bound h_res
            refine ⟨i, hi, ?_, h_h, h_arr⟩
            omega
      · contradiction
    · contradiction

lemma binarySearchAux_complete (arr : Array Nat) (target : Nat) (low high : Nat) (h_bound : high ≤ arr.size)
    (h_sorted : ArraySorted arr)
    (i : Nat) (hi : i < arr.size) (h_low : low ≤ i) (h_high : i < high) (h_eq : arr[i] = target)
    (fuel : Nat) (h_fuel : high - low ≤ fuel) :
    binarySearchAux arr target low high h_bound fuel = true := by
  induction fuel generalizing arr target low high h_bound i hi h_low h_high h_eq with
  | zero =>
    have : high ≤ low := by omega
    have : high > low := by omega
    omega
  | succ f ih =>
    dsimp [binarySearchAux]
    have h_lt : low < high := by omega
    rw [if_pos h_lt]
    let mid := low + (high - low) / 2
    have h_mid : mid < arr.size := by omega
    rw [if_pos h_mid]
    let val := arr[mid]
    by_cases h_val_eq : val = target
    · rw [if_pos h_val_eq]
    · rw [if_neg h_val_eq]
      by_cases h_target_lt : target < val
      · rw [if_pos h_target_lt]
        have h_i_mid : i < mid := by
          by_contra h_not
          have h_mid_le_i : mid ≤ i := by omega
          have h_le := h_sorted mid i h_mid hi h_mid_le_i
          have : arr[mid] = val := rfl
          omega
        apply ih arr target low mid (by omega) i hi h_low h_i_mid h_eq f
        omega
      · rw [if_neg h_target_lt]
        have h_mid_i : mid < i := by
          by_contra h_not
          have h_i_le_mid : i ≤ mid := by omega
          have h_le := h_sorted i mid hi h_mid h_i_le_mid
          have : arr[mid] = val := rfl
          omega
        apply ih arr target (mid + 1) high h_bound i hi h_mid_i h_high h_eq f
        omega

theorem main_theorem (arr : Array Nat) (target : Nat) (h_sorted : ArraySorted arr) :
    binarySearch arr target = true ↔ ∃ (i : Nat) (h : i < arr.size), arr[i] = target := by
  unfold binarySearch
  constructor
  · intro h_res
    obtain ⟨i, hi, _, _, h_arr⟩ := binarySearchAux_sound arr target 0 arr.size (by omega) (arr.size + 1) h_res
    exact ⟨i, hi, h_arr⟩
  · rintro ⟨i, hi, h_arr⟩
    apply binarySearchAux_complete arr target 0 arr.size (by omega) h_sorted i hi (by omega) hi h_arr (arr.size + 1)
    have : arr.size - 0 = arr.size := by omega
    omega
