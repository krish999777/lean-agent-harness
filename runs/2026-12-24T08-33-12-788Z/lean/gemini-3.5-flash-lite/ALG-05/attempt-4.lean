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
    rcases ih with ⟨ih_val, ih_dec⟩
    have h_enc := rleEncode xs
    cases h_enc_cases : h_enc with
    | nil =>
      constructor
      · simp [rleEncode, h_enc_cases]
        exact Nat.zero_lt_one
      · simp [rleEncode, h_enc_cases, rleDecode, replicate]
        have h_xs : xs = [] := by rw [← ih_dec, h_enc_cases]
        rw [h_xs]
    | cons p rest =>
      cases p with
      | mk v c =>
        have h_step : rleEncode (x :: xs) =
          if x = v then (v, c + 1) :: rest else (x, 1) :: (v, c) :: rest := by
          dsimp [rleEncode]
          rw [h_enc_cases]
        by_cases hxv : x = v
        · constructor
          · rw [h_step]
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
          · rw [h_step]
            rw [if_pos hxv]
            dsimp [rleDecode]
            have h_rep : replicate (c + 1) v = v :: replicate c v := rfl
            rw [h_rep]
            have h_sub : replicate c v ++ rleDecode rest = rleDecode ((v, c) :: rest) := rfl
            rw [h_sub]
            rw [← h_enc_cases, ih_dec, hxv]
        · constructor
          · rw [h_step]
            rw [if_neg hxv]
            dsimp [ValidRLE]
            refine ⟨Nat.zero_lt_one, hxv, ih_val⟩
          · rw [h_step]
            rw [if_neg hxv]
            dsimp [rleDecode]
            have h_rep1 : replicate 1 x = [x] := rfl
            rw [h_rep1]
            rw [← h_enc_cases, ih_dec]
