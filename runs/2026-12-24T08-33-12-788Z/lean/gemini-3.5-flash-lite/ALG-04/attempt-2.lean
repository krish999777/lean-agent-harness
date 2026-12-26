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
  induction xs with
  | nil =>
    cases h
  | cons y ys ih =>
    cases h with
    | inl h_eq =>
      subst h_eq
      refine ⟨rfl, ?_, ?_⟩
      · dsimp [removeFirst, countElem]
        split
        · rfl
        · contradiction
      · intro v hv
        dsimp [removeFirst, countElem]
        split
        · contradiction
        · rfl
    | inr h_mem =>
      by_cases h_yx : y = x
      · subst h_yx
        refine ⟨rfl, ?_, ?_⟩
        · dsimp [removeFirst, countElem]
          split
          · rfl
          · contradiction
        · intro v hv
          dsimp [removeFirst, countElem]
          split
          · contradiction
          · rfl
      · have ih_all := ih h_mem
        have ih_len := ih_all.1
        have ih_count_x := ih_all.2.1
        have ih_count_v := ih_all.2.2
        refine ⟨?_, ?_, ?_⟩
        · dsimp [removeFirst]
          split
          · contradiction
          · dsimp [List.length]
            exact congrArg (fun n => n + 1) ih_len
        · dsimp [removeFirst, countElem]
          split
          · contradiction
          · exact ih_count_x
        · intro v hv
          dsimp [removeFirst, countElem]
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
