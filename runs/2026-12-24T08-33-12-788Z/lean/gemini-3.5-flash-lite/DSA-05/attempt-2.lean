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
  | [(v, m)] => m = v
  | (v, m) :: (v', m') :: rest => m = min v m' ∧ ValidMinStack ((v', m') :: rest)

theorem min_prop (s : MinStack) (m : Nat) (hs : ValidMinStack s) (hm : getMin s = some m) :
    m ∈ toList s ∧ ∀ y ∈ toList s, m ≤ y := by
  induction s generalizing m with
  | nil =>
    cases hm
  | cons p rest =>
    cases p with
    | mk v m' =>
      dsimp [getMin] at hm
      injection hm with hm_eq
      subst hm_eq
      cases rest with
      | nil =>
        dsimp [ValidMinStack] at hs
        subst hs
        constructor
        · rw [toList, List.mem_cons]; left; rfl
        · intro y hy
          rw [toList, List.mem_cons] at hy
          cases hy with
          | inl h1 => subst h1; exact Nat.le_refl m'
          | inr h2 => contradiction
      | cons p2 rest' =>
        cases p2 with
        | mk v2 m2 =>
          dsimp [ValidMinStack] at hs
          cases hs with
          | intro h_m_eq h_valid_rest =>
            have h_get : getMin (p2 :: rest') = some m2 := rfl
            have ih := min_prop (p2 :: rest') m2 h_valid_rest h_get
            cases ih with
            | intro h_in_rest h_le_rest =>
              rw [h_m_eq]
              by_cases hle : v ≤ m2
              · rw [if_pos hle]
                constructor
                · rw [toList, List.mem_cons]; left; rfl
                · intro y hy
                  rw [toList, List.mem_cons] at hy
                  cases hy with
                  | inl h1 => subst h1; exact Nat.le_refl v
                  | inr h2 =>
                    have := h_le_rest y h2
                    exact Nat.le_trans hle this
              · rw [if_neg hle]
                constructor
                · rw [toList, List.mem_cons]; right; exact h_in_rest
                · intro y hy
                  rw [toList, List.mem_cons] at hy
                  cases hy with
                  | inl h1 =>
                    subst h1
                    have h_tot := Nat.le_total v m2
                    cases h_tot with
                    | inl h1' => exact False.elim (hle h1')
                    | inr h2' => exact h2'
                  | inr h2 =>
                    exact h_le_rest y h2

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
      rfl
    | cons p rest =>
      cases p with
      | mk v m =>
        cases rest with
        | nil =>
          dsimp [push, ValidMinStack]
          dsimp [ValidMinStack] at hs
          subst hs
          constructor
          · rfl
          · rfl
        | cons p2 rest' =>
          cases p2 with
          | mk v2 m2 =>
            dsimp [push, ValidMinStack]
            constructor
            · rfl
            · exact hs
  · intro s hs
    cases s with
    | nil =>
      dsimp [getMin, toList]
      constructor <;> intro h <;> exact h
    | cons p rest =>
      cases p with
      | mk v m =>
        dsimp [getMin, toList]
        constructor
        · intro h; contradiction
        · intro h; contradiction
  · intro s m hs hm
    exact min_prop s m hs hm
