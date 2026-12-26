def indexOf (x : Nat) (xs : List Nat) : Option Nat :=
  match xs with
  | [] => none
  | y :: ys =>
    if x = y then
      some 0
    else
      match indexOf x ys with
      | none => none
      | some k => some (k + 1)

private theorem indexOf_cons_eq {x y : Nat} {ys : List Nat} (h : x = y) :
    indexOf x (y :: ys) = some 0 := by
  unfold indexOf
  dsimp
  rw [if_pos h]

private theorem indexOf_cons_ne_none {x y : Nat} {ys : List Nat} (hxy : x ≠ y)
    (hrec : indexOf x ys = none) :
    indexOf x (y :: ys) = none := by
  unfold indexOf
  dsimp
  rw [if_neg hxy, hrec]

private theorem indexOf_cons_ne_some {x y : Nat} {ys : List Nat} {k : Nat} (hxy : x ≠ y)
    (hrec : indexOf x ys = some k) :
    indexOf x (y :: ys) = some (k + 1) := by
  unfold indexOf
  dsimp
  rw [if_neg hxy, hrec]

theorem main_theorem :
    ∀ (x : Nat) (xs : List Nat),
      (indexOf x xs = none ↔ x ∉ xs) ∧
      ∀ i, indexOf x xs = some i →
        ∃ (h : i < xs.length), xs[i] = x ∧ ∀ (j : Nat) (hj : j < i), xs[j] ≠ x := by
  intro x xs
  induction xs with
  | nil =>
    constructor
    · constructor
      · intro _ hmem
        simp at hmem
      · intro _
        rfl
    · intro i hi
      change none = some i at hi
      cases hi
  | cons y ys ih =>
    by_cases hxy : x = y
    · have hidx : indexOf x (y :: ys) = some 0 := indexOf_cons_eq hxy
      constructor
      · constructor
        · intro h
          rw [hidx] at h
          cases h
        · intro hnot
          exfalso
          exact hnot (by simp [hxy])
      · intro i hi
        rw [hidx] at hi
        injection hi with hi'
        subst hi'
        refine ⟨Nat.zero_lt_succ ys.length, ?_, ?_⟩
        · exact hxy.symm
        · intro j hj
          exact False.elim (Nat.not_lt_zero j hj)
    · cases hrec : indexOf x ys with
      | none =>
        have hidx : indexOf x (y :: ys) = none := indexOf_cons_ne_none hxy hrec
        have hxys : x ∉ ys := ih.1.mp hrec
        constructor
        · constructor
          · intro _ hmem
            simp [hxy, hxys] at hmem
          · intro _
            exact hidx
        · intro i hi
          rw [hidx] at hi
          cases hi
      | some k =>
        have hidx : indexOf x (y :: ys) = some (k + 1) := indexOf_cons_ne_some hxy hrec
        have ⟨hk_lt, hk_eq, hk_min⟩ := ih.2 k hrec
        constructor
        · constructor
          · intro h
            rw [hidx] at h
            cases h
          · intro hnot
            exfalso
            have hxys : x ∉ ys := fun hmem => hnot (by simp [hmem])
            have hnone : indexOf x ys = none := ih.1.mpr hxys
            rw [hrec] at hnone
            cases hnone
        · intro i hi
          rw [hidx] at hi
          injection hi with hi'
          subst hi'
          refine ⟨Nat.succ_lt_succ hk_lt, ?_, ?_⟩
          · exact hk_eq
          · intro j hj
            cases j with
            | zero =>
              intro heq
              exact hxy heq.symm
            | succ j' =>
              exact hk_min j' (Nat.lt_of_succ_lt_succ hj)
