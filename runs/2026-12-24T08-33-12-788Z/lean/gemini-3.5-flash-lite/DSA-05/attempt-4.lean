def MinStack := List (Nat × Nat)

def empty : MinStack := []

def push (x : Nat) (s : MinStack) : MinStack :=
  match s with
  | [] => [(x, x)]
  | (_, m) :: _ => (x, min x m) :: s

def pop (s : MinStack) : Option (Nat × MinStack) :=
  match s with
  | [] => none
  | (v, _) :: rest => some (v, rest)

def getMin (s : MinStack) : Option Nat :=
  match s with
  | [] => none
  | (_, m) :: _ => some m

def toList (s : MinStack) : List Nat :=
  match s with
  | [] => []
  | (v, _) :: rest => v :: toList rest

def ValidMinStack : MinStack → Prop
  | [] => True
  | (v, m) :: rest => ValidMinStack rest ∧ match rest with
    | [] => m = v
    | (v', m') :: _ => m = min v m'

theorem min_prop (s : MinStack) (m : Nat) (hs : ValidMinStack s) (hm : getMin s = some m) :
    m ∈ toList s ∧ ∀ y ∈ toList s, m ≤ y := by
  induction s generalizing m with
  | nil =>
    cases hm
  | cons p rest ih =>
    cases p with
    | mk v min_val =>
      dsimp [getMin] at hm
      injection hm with hm_eq
      subst hm_eq
      have hs_rest := hs.1
      have hs_cond := hs.2
      cases rest with
      | nil =>
        dsimp [ValidMinStack] at hs_cond
        subst hs_cond
        constructor
        · rw [toList, List.mem_cons]
          left; rfl
        · intro y hy
          rw [toList, List.mem_cons] at hy
          cases hy with
          | inl h => subst h; exact Nat.le_refl min_val
          | inr h => cases h
      | cons p2 rest' =>
        cases p2 with
        | mk v2 m2 =>
          dsimp [ValidMinStack] at hs_cond
          have hget : getMin (p2 :: rest') = some m2 := rfl
          have ih_rest := ih m2 hs_rest hget
          constructor
          · rw [toList]
            by_cases hle : v ≤ m2
            · rw [hs_cond, if_pos hle]
              rw [List.mem_cons]
              left; rfl
            · rw [hs_cond, if_neg hle]
              rw [List.mem_cons]
              right; exact ih_rest.1
          · intro y hy
            rw [toList] at hy
            rw [hs_cond]
            cases hy with
            | inl h =>
              subst h
              by_cases hle : v ≤ m2
              · rw [if_pos hle]
                exact Nat.le_refl v
              · rw [if_neg hle]
                have h_tot := Nat.le_total v m2
                cases h_tot with
                | inl h1 => exact False.elim (hle h1)
                | inr h2 => exact h2
            | inr h =>
              by_cases hle : v ≤ m2
              · rw [if_pos hle]
                exact Nat.le_trans hle (ih_rest.2 y h)
              · rw [if_neg hle]
                exact ih_rest.2 y h

theorem main_theorem :
    ValidMinStack empty ∧
    (∀ s x, ValidMinStack s → ValidMinStack (push x s)) ∧
    (∀ s, ValidMinStack s → (getMin s = none ↔ toList s = [])) ∧
    (∀ s m, ValidMinStack s → getMin s = some m → m ∈ toList s ∧ ∀ y ∈ toList s, m ≤ y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [empty, ValidMinStack]
    trivial
  · intro s x hs
    cases s with
    | nil =>
      dsimp [push, ValidMinStack]
      constructor
      · trivial
      · rfl
    | cons p rest =>
      cases p with
      | mk v m =>
        dsimp [push, ValidMinStack]
        constructor
        · exact hs
        · rfl
  · intro s hs
    cases s with
    | nil =>
      dsimp [getMin, toList]
      constructor
      · intro _; rfl
      · intro _; rfl
    | cons p rest =>
      cases p with
      | mk v m =>
        dsimp [getMin, toList]
        constructor
        · intro h; cases h
        · intro h; cases h
  · intro s m hs hm
    exact min_prop s m hs hm
