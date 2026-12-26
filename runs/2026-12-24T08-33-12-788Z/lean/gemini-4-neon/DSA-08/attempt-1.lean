inductive Paren where
  | lparen
  | rparen
  deriving DecidableEq

inductive Balanced : List Paren → Prop where
  | nil : Balanced []
  | wrap : ∀ {s}, Balanced s → Balanced (Paren.lparen :: s ++ [Paren.rparen])
  | append : ∀ {s1 s2}, Balanced s1 → Balanced s2 → Balanced (s1 ++ s2)

def checkBalancedAux : List Paren → Nat → Bool
  | [], 0 => true
  | [], _ + 1 => false
  | Paren.lparen :: rest, depth => checkBalancedAux rest (depth + 1)
  | Paren.rparen :: _, 0 => false
  | Paren.rparen :: rest, depth + 1 => checkBalancedAux rest depth

def checkBalanced (s : List Paren) : Bool :=
  checkBalancedAux s 0

private theorem append_assoc {α : Type} (a b c : List α) : (a ++ b) ++ c = a ++ (b ++ c) := by
  induction a with
  | nil => rfl
  | cons x _ ih => exact congrArg (fun l => x :: l) ih

private theorem append_nil {α : Type} (a : List α) : a ++ [] = a := by
  induction a with
  | nil => rfl
  | cons x _ ih => exact congrArg (fun l => x :: l) ih

private theorem checkBalancedAux_append {s : List Paren} (h : Balanced s) :
    ∀ (rest : List Paren) (d : Nat), checkBalancedAux (s ++ rest) d = checkBalancedAux rest d := by
  induction h with
  | nil =>
    intro rest d
    rfl
  | @wrap s _ ih =>
    intro rest d
    have h1 : (Paren.lparen :: s ++ [Paren.rparen]) ++ rest =
        Paren.lparen :: (s ++ (Paren.rparen :: rest)) :=
      congrArg (fun l => Paren.lparen :: l) (append_assoc s [Paren.rparen] rest)
    rw [h1]
    exact ih (Paren.rparen :: rest) (d + 1)
  | @append _ _ _ _ ih1 ih2 =>
    intro rest d
    rw [append_assoc, ih1, ih2]

private theorem balanced_imp_check {s : List Paren} (h : Balanced s) : checkBalanced s = true := by
  unfold checkBalanced
  rw [← append_nil s]
  exact checkBalancedAux_append h [] 0

private def BalancedWithDepth : Nat → List Paren → Prop
  | 0, s => Balanced s
  | d + 1, s => ∃ s1 s2, s = s1 ++ Paren.rparen :: s2 ∧ Balanced s1 ∧ BalancedWithDepth d s2

private theorem BalancedWithDepth.prepend {d : Nat} {w s : List Paren}
    (hw : Balanced w) (hs : BalancedWithDepth d s) :
    BalancedWithDepth d (w ++ s) := by
  cases d with
  | zero => exact Balanced.append hw hs
  | succ _ =>
    dsimp [BalancedWithDepth] at hs ⊢
    match hs with
    | ⟨s1, s2, h_eq, hs1, hs2⟩ =>
      exact ⟨w ++ s1, s2, by rw [h_eq, append_assoc], Balanced.append hw hs1, hs2⟩

private theorem checkBalancedAux_imp_balancedWithDepth :
    ∀ (s : List Paren) (d : Nat), checkBalancedAux s d = true → BalancedWithDepth d s
  | [], 0, _ => Balanced.nil
  | [], _ + 1, h => Bool.noConfusion h
  | Paren.lparen :: rest, d, h => by
    have ih : BalancedWithDepth (d + 1) rest :=
      checkBalancedAux_imp_balancedWithDepth rest (d + 1) h
    dsimp [BalancedWithDepth] at ih
    match ih with
    | ⟨s1, s2, h_eq, hs1, hs2⟩ =>
      have hw : Balanced (Paren.lparen :: s1 ++ [Paren.rparen]) := Balanced.wrap hs1
      have h_res : BalancedWithDepth d ((Paren.lparen :: s1 ++ [Paren.rparen]) ++ s2) :=
        BalancedWithDepth.prepend hw hs2
      have h_list : (Paren.lparen :: s1 ++ [Paren.rparen]) ++ s2 = Paren.lparen :: rest := by
        rw [h_eq]
        exact congrArg (fun l => Paren.lparen :: l) (append_assoc s1 [Paren.rparen] s2)
      rw [← h_list]
      exact h_res
  | Paren.rparen :: _, 0, h => Bool.noConfusion h
  | Paren.rparen :: rest, d + 1, h =>
    ⟨[], rest, rfl, Balanced.nil, checkBalancedAux_imp_balancedWithDepth rest d h⟩

private theorem check_imp_balanced {s : List Paren} (h : checkBalanced s = true) : Balanced s :=
  checkBalancedAux_imp_balancedWithDepth s 0 h

theorem main_theorem : ∀ (s : List Paren), checkBalanced s = true ↔ Balanced s :=
  fun s => ⟨check_imp_balanced, balanced_imp_check⟩
