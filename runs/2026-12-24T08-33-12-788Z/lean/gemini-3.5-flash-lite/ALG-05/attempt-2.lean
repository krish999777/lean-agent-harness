def replicate (n : Nat) (a : Nat) : List Nat :=
  match n with
  | 0 => []
  | n + 1 => a :: replicate n a

def rleDecode : List (Nat × Nat) → List Nat
  | [] => []
  | (v, c) :: rest => replicate c v ++ rleDecode rest

def rleEncode : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs =>
    match rleEncode xs with
    | [] => [(x, 1)]
    | (v, c) :: rest =>
      if x = v then
        (v, c + 1) :: rest
      else
        (x, 1) :: (v, c) :: rest

def ValidRLE : List (Nat × Nat) → Prop
  | [] => True
  | [p] => p.2 > 0
  | p1 :: p2 :: rest => p1.2 > 0 ∧ p1.1 ≠ p2.1 ∧ ValidRLE (p2 :: rest)

theorem main_theorem (xs : List Nat) : ValidRLE (rleEncode xs) ∧ rleDecode (rleEncode xs) = xs := by
  induction xs with
  | nil =>
    constructor
    · exact True.intro
    · rfl
  | cons x xs ih =>
    have ih_val := ih.1
    have ih_dec := ih.2
    dsimp [rleEncode]
    generalize henc : rleEncode xs = enc
    rw [henc] at ih_val ih_dec
    cases enc with
    | nil =>
      constructor
      · dsimp [ValidRLE]
        exact Nat.zero_lt_one
      · dsimp [rleDecode, replicate]
        rw [ih_dec]
    | cons p rest =>
      cases p with
      | mk v c =>
        by_cases hxv : x = v
        · constructor
          · dsimp [ValidRLE]
            rw [if_pos hxv]
            cases rest with
            | nil =>
              dsimp [ValidRLE] at ih_val ⊢
              exact Nat.succ_pos c
            | cons p2 rest2 =>
              cases p2 with
              | mk v2 c2 =>
                dsimp [ValidRLE] at ih_val ⊢
                exact ⟨Nat.succ_pos c, ih_val.2.1, ih_val.2.2⟩
          · dsimp [rleDecode, replicate]
            rw [if_pos hxv]
            have h_rep : replicate (c + 1) v = v :: replicate c v := rfl
            rw [h_rep]
            have h_app : (v :: replicate c v) ++ rleDecode rest = v :: (replicate c v ++ rleDecode rest) := rfl
            rw [h_app]
            have h_dec_sub : replicate c v ++ rleDecode rest = rleDecode ((v, c) :: rest) := rfl
            rw [h_dec_sub, ih_dec]
        · constructor
          · dsimp [ValidRLE]
            rw [if_neg hxv]
            exact ⟨Nat.zero_lt_one, hxv, ih_val⟩
          · dsimp [rleDecode, replicate]
            rw [if_neg hxv]
            rw [ih_dec]
