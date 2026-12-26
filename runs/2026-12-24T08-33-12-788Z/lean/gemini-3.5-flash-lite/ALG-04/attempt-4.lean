def countElem (v : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => if y = v then countElem v ys + 1 else countElem v ys

def removeFirst (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y = x then ys else y :: removeFirst x ys

theorem main_theorem (x : Nat) (xs : List Nat) (h : x ∈ xs) :
    (removeFirst x xs).length + 1 = xs.length ∧
    countElem x (removeFirst x xs) + 1 = countElem x xs ∧
    ∀ v, v ≠ x → countElem v (removeFirst x xs) = countElem v xs := by
  induction h with
  | head ys =>
    dsimp [removeFirst, countElem]
    refine ⟨rfl, rfl, ?_⟩
    intro v hv
    dsimp [countElem]
    split
    · rename_i h_xv
      exact (hv h_xv.symm).elim
    · rfl
  | tail y h_mem ih =>
    by_cases h_yx : y = x
    · subst h_yx
      dsimp [removeFirst, countElem]
      refine ⟨rfl, rfl, ?_⟩
      intro v hv
      dsimp [countElem]
      split
      · rename_i h_xv
        exact (hv h_xv.symm).elim
      · rfl
    · dsimp [removeFirst]
      split
      · contradiction
      · have ih_len := ih.1
        have ih_count_x := ih.2.1
        have ih_count_v := ih.2.2
        refine ⟨?_, ?_, ?_⟩
        · dsimp [List.length]
          exact congrArg (fun n => n + 1) ih_len
        · dsimp [countElem]
          split
          · contradiction
          · exact ih_count_x
        · intro v hv
          dsimp [countElem]
          split
          · contradiction
          · by_cases h_yv : y = v
            · subst h_yv
              dsimp [countElem]
              split
              · contradiction
              · exact congrArg (fun n => n + 1) (ih_count_v v hv)
            · dsimp [countElem]
              split
              · contradiction
              · exact ih_count_v v hv

#print axioms main_theorem
