def rleCons (x : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(x, 1)]
  | (v, c) :: rest =>
    if x = v then (v, c + 1) :: rest
    else (x, 1) :: (v, c) :: rest

def rleEncode : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => rleCons x (rleEncode xs)

def repeatNat (val : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => val :: repeatNat val n

def rleDecode : List (Nat × Nat) → List Nat
  | [] => []
  | (v, c) :: rest => repeatNat v c ++ rleDecode rest

def ValidRLE : List (Nat × Nat) → Prop
  | [] => True
  | (v, c) :: rest =>
    c > 0 ∧
    (match rest with
     | [] => True
     | (v', _) :: _ => v ≠ v') ∧
    ValidRLE rest

theorem validRLE_rleCons (x : Nat) (enc : List (Nat × Nat))
    (h : ValidRLE enc) : ValidRLE (rleCons x enc) := by
  cases enc with
  | nil =>
    exact And.intro (Nat.zero_lt_succ 0) (And.intro True.intro True.intro)
  | cons p rest =>
    cases p with
    | mk v c =>
      dsimp only [rleCons]
      cases Nat.decEq x v with
      | isTrue hxv =>
        rewrite [if_pos hxv]
        exact And.intro (Nat.zero_lt_succ c) (And.right h)
      | isFalse hxv =>
        rewrite [if_neg hxv]
        exact And.intro (Nat.zero_lt_succ 0) (And.intro hxv h)

theorem rleEncode_valid : ∀ (xs : List Nat), ValidRLE (rleEncode xs)
  | [] => True.intro
  | x :: xs => validRLE_rleCons x (rleEncode xs) (rleEncode_valid xs)

theorem rleDecode_rleCons (x : Nat) (enc : List (Nat × Nat)) :
    rleDecode (rleCons x enc) = x :: rleDecode enc := by
  cases enc with
  | nil =>
    rfl
  | cons p rest =>
    cases p with
    | mk v c =>
      dsimp only [rleCons]
      cases Nat.decEq x v with
      | isTrue hxv =>
        rewrite [if_pos hxv]
        rewrite [hxv]
        rfl
      | isFalse hxv =>
        rewrite [if_neg hxv]
        rfl

theorem rleDecode_rleEncode : ∀ (xs : List Nat), rleDecode (rleEncode xs) = xs
  | [] => rfl
  | x :: xs =>
    Eq.trans
      (rleDecode_rleCons x (rleEncode xs))
      (congrArg (List.cons x) (rleDecode_rleEncode xs))

theorem main_theorem : ∀ (xs : List Nat), ValidRLE (rleEncode xs) ∧ rleDecode (rleEncode xs) = xs :=
  fun xs => And.intro (rleEncode_valid xs) (rleDecode_rleEncode xs)
