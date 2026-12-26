set_option linter.unusedVariables false

inductive Paren where
  | lparen
  | rparen
  deriving DecidableEq

open Paren

def checkBalancedAux : List Paren → Nat → Bool
  | [], 0 => true
  | [], _ => false
  | lparen :: s, d => checkBalancedAux s (d + 1)
  | rparen :: s, 0 => false
  | rparen :: s, d + 1 => checkBalancedAux s d

def checkBalanced (s : List Paren) : Bool :=
  checkBalancedAux s 0

inductive Balanced : List Paren → Prop where
  | empty : Balanced []
  | wrap (s : List Paren) : Balanced s → Balanced (lparen :: (s ++ [rparen]))
  | append (s1 s2 : List Paren) : Balanced s1 → Balanced s2 → Balanced (s1 ++ s2)

lemma checkBalancedAux_append (s1 s2 : List Paren) (d : Nat) 
  (h1 : checkBalancedAux s1 d = true) 
  (h2 : checkBalancedAux s2 0 = true) : 
  checkBalancedAux (s1 ++ s2) d = true := by
  induction s1 generalizing d with
  | nil =>
    have h_zero : d = 0 := by
      cases d with
      | zero => rfl
      | succ _ => contradiction
    subst h_zero
    exact h2
  | cons p s1' ih =>
    cases p with
    | lparen =>
      dsimp [checkBalancedAux]
      exact ih (d + 1) h1
    | rparen =>
      cases d with
      | zero => contradiction
      | succ d' =>
        dsimp [checkBalancedAux]
        exact ih d' h1

lemma checkBalancedAux_wrap (s : List Paren) (d : Nat)
  (h : checkBalancedAux s d = true) :
  checkBalancedAux (s ++ [rparen]) (d + 1) = true := by
  induction s generalizing d with
  | nil =>
    cases d with
    | zero => rfl
    | succ _ => contradiction
  | cons p s' ih =>
    cases p with
    | lparen =>
      dsimp [checkBalancedAux]
      exact ih (d + 1) h
    | rparen =>
      cases d with
      | zero => contradiction
      | succ d' =>
        dsimp [checkBalancedAux]
        exact ih d' h

theorem balanced_implies_checkBalanced (s : List Paren) (h : Balanced s) : checkBalanced s = true := by
  induction h with
  | empty => rfl
  | wrap s_inner _ ih =>
    unfold checkBalanced
    change checkBalancedAux (s_inner ++ [rparen]) 1 = true
    exact checkBalancedAux_wrap s_inner 0 ih
  | append s1 s2 _ _ ih1 ih2 =>
    unfold checkBalanced
    exact checkBalancedAux_append s1 s2 0 ih1 ih2

inductive BalancedFrom : List Paren → Nat → Prop where
  | empty : BalancedFrom [] 0
  | lparen (s : List Paren) (d : Nat) : BalancedFrom s (d + 1) → BalancedFrom (lparen :: s) d
  | rparen (s : List Paren) (d : Nat) : BalancedFrom s d → BalancedFrom (rparen :: s) (d + 1)

lemma checkBalancedAux_iff_balancedFrom (s : List Paren) (d : Nat) :
  checkBalancedAux s d = true ↔ BalancedFrom s d := by
  constructor
  · intro h
    induction s generalizing d with
    | nil =>
      have h_zero : d = 0 := by
        cases d with
        | zero => rfl
        | succ d' =>
          have h_false : checkBalancedAux [] (d' + 1) = false := rfl
          rw [h_false] at h
          contradiction
      subst h_zero
      exact BalancedFrom.empty
    | cons p s' ih =>
      cases p with
      | lparen =>
        exact BalancedFrom.lparen s' d (ih (d + 1) h)
      | rparen =>
        cases d with
        | zero =>
          have h_false : checkBalancedAux (rparen :: s') 0 = false := rfl
          rw [h_false] at h
          contradiction
        | succ d' =>
          exact BalancedFrom.rparen s' d' (ih d' h)
  · intro h
    induction h with
    | empty => rfl
    | lparen _ _ _ ih =>
      dsimp [checkBalancedAux]
      exact ih
    | rparen _ _ _ ih =>
      dsimp [checkBalancedAux]
      exact ih

def prependLparens : Nat → List Paren → List Paren
  | 0, s => s
  | d + 1, s => lparen :: prependLparens d s

lemma prependLparens_cons_lparen (d : Nat) (s : List Paren) :
  prependLparens d (lparen :: s) = prependLparens (d + 1) s := by
  induction d generalizing s with
  | zero => rfl
  | succ k ih =>
    dsimp [prependLparens]
    exact ih s

theorem balancedFrom_implies_balanced (s : List Paren) (d : Nat) (h : BalancedFrom s d) : Balanced (prependLparens d s) := by
  induction h with
  | empty => exact Balanced.empty
  | lparen s' d' _ ih =>
    have h_eq : prependLparens d' (lparen :: s') = prependLparens (d' + 1) s' := prependLparens_cons_lparen d' s'
    rw [h_eq]
    exact ih
  | rparen s' d' _ ih =>
    dsimp [prependLparens]
    have h_lp : Balanced [lparen, rparen] := by
      have h_def : [lparen, rparen] = lparen :: ([] ++ [rparen]) := rfl
      rw [h_def]
      exact Balanced.wrap [] Balanced.empty
    cases d' with
    | zero =>
      dsimp [prependLparens]
      exact Balanced.append [lparen, rparen] s' h_lp ih
    | succ k =>
      dsimp [prependLparens]
      have h_wrap : Balanced (lparen :: (prependLparens k (rparen :: s') ++ [rparen])) :=
        Balanced.wrap (prependLparens k (rparen :: s')) ih
      have h_eq : lparen :: prependLparens k (rparen :: s') = [lparen, rparen] ++ prependLparens k s' := by
        cases k with
        | zero =>
          dsimp [prependLparens]
          rfl
        | succ _ =>
          dsimp [prependLparens]
          rfl
      exact Balanced.append [lparen, rparen] (prependLparens k s') h_lp ih

theorem checkBalanced_implies_balanced (s : List Paren) (h : checkBalanced s = true) : Balanced s := by
  have h_bf : BalancedFrom s 0 := (checkBalancedAux_iff_balancedFrom s 0).mp h
  have h_res := balancedFrom_implies_balanced s 0 h_bf
  change Balanced (prependLparens 0 s) at h_res
  exact h_res

theorem main_theorem (s : List Paren) : checkBalanced s = true ↔ Balanced s := 
  ⟨fun h => checkBalanced_implies_balanced s h, 
   fun h => balanced_implies_checkBalanced s h⟩
