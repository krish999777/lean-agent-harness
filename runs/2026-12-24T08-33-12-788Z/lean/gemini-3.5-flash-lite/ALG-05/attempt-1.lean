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
  | (v, c) :: [] => c > 0
  | (v1, c1) :: (v2, c2) :: rest => c1 > 0 ∧ v1 ≠ v2 ∧ ValidRLE ((v2, c2) :: rest)

theorem main_theorem (xs : List Nat) : ValidRLE (rleEncode xs) ∧ rleDecode (rleEncode xs) = xs := by
  induction xs with
  | nil =>
    constructor
    · rfl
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
        decide
      · dsimp [rleDecode, replicate]
        rw [ih_dec]
    | cons p rest =>
      cases p with
      | mk v c =>
        by_cases hxv : x = v
        · rw [if_pos hxv]
          constructor
          · cases rest with
            | nil =>
              dsimp [ValidRLE] at ih_val ⊢
              exact Nat.succ_pos c
            | cons p2 rest2 =>
              cases p2 with
              | mk v2 c2 =>
                dsimp [ValidRLE] at ih_val ⊢
                refine ⟨Nat.succ_pos c, ih_val.2.1, ih_val.2.2⟩
          · dsimp [rleDecode, replicate]
            have h1 : replicate c v ++ rleDecode rest = rleDecode ((v, c) :: rest) := rfl
            rw [h1, henc, ih_dec, hxv]
        · rw [if_neg hxv]
          constructor
          · dsimp [ValidRLE]
            constructor
            · decide
            · constructor
              · exact hxv
              · exact ih_val
          · dsimp [rleDecode, replicate]
            rw [henc, ih_dec]
