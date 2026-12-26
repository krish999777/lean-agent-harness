def ArraySorted (arr : Array Nat) : Prop :=
  ∀ (i j : Nat) (hi : i < arr.size) (hj : j < arr.size), i ≤ j → arr[i] ≤ arr[j]

def binarySearchAux (arr : Array Nat) (target : Nat) (low high : Nat) (h_bound : high ≤ arr.size) : Bool :=
  if h : low < high then
    let mid := low + (high - low) / 2
    have h_mid : mid < arr.size := by omega
    let val := arr[mid]
    if h_eq : val = target then
      true
    else if h_lt : target < val then
      binarySearchAux arr target low mid (by omega)
    else
      binarySearchAux arr target (mid + 1) high h_bound
  else
    false
termination_by high - low

def binarySearch (arr : Array Nat) (target : Nat) : Bool :=
  binarySearchAux arr target 0 arr.size (le_refl arr.size)

lemma binarySearchAux_sound (arr : Array Nat) (target : Nat) (low high : Nat) (h_bound : high ≤ arr.size)
    (h_res : binarySearchAux arr target low high h_bound = true) :
    ∃ (i : Nat) (h : i < arr.size), low ≤ i ∧ i < high ∧ arr[i] = target := by
  induction arr target low high h_bound using binarySearchAux.induct
  rename_i arr target low high h_bound ih1 ih2
  dsimp [binarySearchAux] at h_res ⊢
  split at h_res
  · rename_i h_lt
    let mid := low + (high - low) / 2
    have h_mid : mid < arr.size := by omega
    split at h_res
    · rename_i h_eq
      refine ⟨mid, h_mid, ?_, ?_, h_eq⟩
      · omega
      · omega
    · rename_i h_ne
      split at h_res
      · rename_i h_lt_val
        obtain ⟨i, hi, h_l, h_m, h_arr⟩ := ih1 h_res
        refine ⟨i, hi, h_l, ?_, h_arr⟩
        omega
      · rename_i h_ge_val
        obtain ⟨i, hi, h_m, h_h, h_arr⟩ := ih2 h_res
        refine ⟨i, hi, ?_, h_h, h_arr⟩
        omega
  · contradiction

lemma binarySearchAux_complete (arr : Array Nat) (target : Nat) (low high : Nat) (h_bound : high ≤ arr.size)
    (h_sorted : ArraySorted arr)
    (i : Nat) (hi : i < arr.size) (h_low : low ≤ i) (h_high : i < high) (h_eq : arr[i] = target) :
    binarySearchAux arr target low high h_bound = true := by
  induction arr target low high h_bound using binarySearchAux.induct generalizing i with
  | _ =>
    rename_i arr target low high h_bound ih1 ih2
    dsimp [binarySearchAux]
    split
    · rename_i h_lt
      let mid := low + (high - low) / 2
      have h_mid : mid < arr.size := by omega
      let val := arr[mid]
      split
      · rename_i h_eq_val
        rfl
      · rename_i h_ne_val
        split
        · rename_i h_lt_val
          have h_i_mid : i < mid := by
            by_contra h_not
            have : mid ≤ i := by omega
            have : arr[mid] ≤ arr[i] := h_sorted mid i h_mid hi this
            omega
          apply ih1
          · exact hi
          · exact h_low
          · exact h_i_mid
          · exact h_eq
        · rename_i h_ge_val
          have h_mid_i : mid < i := by
            by_contra h_not
            have : i ≤ mid := by omega
            have : arr[i] ≤ arr[mid] := h_sorted i mid hi h_mid this
            omega
          apply ih2
          · exact hi
          · omega
          · exact h_high
          · exact h_eq
    · omega

theorem main_theorem (arr : Array Nat) (target : Nat) (h_sorted : ArraySorted arr) :
    binarySearch arr target = true ↔ ∃ (i : Nat) (h : i < arr.size), arr[i] = target := by
  unfold binarySearch
  constructor
  · intro h_res
    obtain ⟨i, hi, _, _, h_arr⟩ := binarySearchAux_sound arr target 0 arr.size (le_refl arr.size) h_res
    exact ⟨i, hi, h_arr⟩
  · rintro ⟨i, hi, h_arr⟩
    apply binarySearchAux_complete arr target 0 arr.size (le_refl arr.size) h_sorted i hi (by omega) hi h_arr
