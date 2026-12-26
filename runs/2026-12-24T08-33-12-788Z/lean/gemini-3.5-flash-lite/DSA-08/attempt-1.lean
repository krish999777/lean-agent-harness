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
  | wrap (s : List Paren) : Balanced s → Balanced (lparen :: s ++ [rparen])
  | append (s1 s2 : List Paren) : Balanced s1 → Balanced s2 → Balanced (s1 ++ s2)

lemma checkBalancedAux_append (s1 s2 : List Paren) (d : Nat) 
  (h1 : checkBalancedAux s1 d = true) 
  (h2 : checkBalancedAux s2 0 = true) : 
  checkBalancedAux (s1 ++ s2) d = true := by
  induction s1 generalizing d with
  | nil =>
    have : d = 0 := by
      cases d with
      | zero => rfl
      | succ d' => contradiction
    subst this
    exact h2
  | cons p s1' ih =>
    cases p with
    | lparen =>
      simp [checkBalancedAux]
      exact ih (d + 1) h1
    | rparen =>
      cases d with
      | zero =>
        contradiction
      | succ d' =>
        simp [checkBalancedAux]
        exact ih d' h1

lemma checkBalancedAux_wrap (s : List Paren) (d : Nat)
  (h : checkBalancedAux s d = true) :
  checkBalancedAux (s ++ [rparen]) (d + 1) = true := by
  induction s generalizing d with
  | nil =>
    have : d = 0 := by
      cases d with
      | zero => rfl
      | succ d' => contradiction
    subst this
    simp [checkBalancedAux]
  | cons p s' ih =>
    cases p with
    | lparen =>
      simp [checkBalancedAux]
      exact ih (d + 1) h
    | rparen =>
      cases d with
      | zero => contradiction
      | succ d' =>
        simp [checkBalancedAux]
        exact ih d' h

theorem balanced_implies_checkBalanced (s : List Paren) (h : Balanced s) : checkBalanced s = true := by
  induction h with
  | empty => rfl
  | wrap s hs ih =>
    unfold checkBalanced
    have h1 : checkBalancedAux (lparen :: (s ++ [rparen])) 0 = checkBalancedAux (s ++ [rparen]) 1 := rfl
    rw [h1]
    have ih_d : checkBalancedAux s 0 = true := ih
    exact checkBalancedAux_wrap s 0 ih_d
  | append s1 s2 hs1 hs2 ih1 ih2 =>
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
      have : d = 0 := by
        cases d with
        | zero => rfl
        | succ d' =>
          have : checkBalancedAux [] (d' + 1) = false := rfl
          rw [this] at h
          contradiction
      subst this
      exact BalancedFrom.empty
    | cons p s' ih =>
      cases p with
      | lparen =>
        have h' : checkBalancedAux s' (d + 1) = true := h
        exact BalancedFrom.lparen s' d (ih (d + 1) h')
      | rparen =>
        cases d with
        | zero =>
          have : checkBalancedAux (rparen :: s') 0 = false := rfl
          rw [this] at h
          contradiction
        | succ d' =>
          have h' : checkBalancedAux s' d' = true := h
          exact BalancedFrom.rparen s' d' (ih d' h')
  · intro h
    induction h with
    | empty => rfl
    | lparen s d _ ih =>
      simp [checkBalancedAux]
      exact ih
    | rparen s d _ ih =>
      simp [checkBalancedAux]
      exact ih

def prependLparens : Nat → List Paren → List Paren
  | 0, s => s
  | d + 1, s => lparen :: prependLparens d s

lemma prependLparens_cons_lparen (d : Nat) (s : List Paren) :
  prependLparens d (lparen :: s) = prependLparens (d + 1) s := by
  induction d generalizing s with
  | zero => rfl
  | succ k ih =>
    simp [prependLparens]
    exact ih s

theorem balancedFrom_implies_balanced (s : List Paren) (d : Nat) (h : BalancedFrom s d) : Balanced (prependLparens d s) := by
  induction h with
  | empty => exact Balanced.empty
  | lparen s' d' h_bf ih =>
    have : prependLparens d' (lparen :: s') = prependLparens (d' + 1) s' := prependLparens_cons_lparen d' s'
    rw [this]
    exact ih
  | rparen s' d' h_bf ih =>
    simp [prependLparens]
    have h_bal : Balanced (prependLparens d' s') := ih
    have h_lp : Balanced [lparen, rparen] := by
      have : [lparen, rparen] = lparen :: [] ++ [rparen] := rfl
      rw [this]
      exact Balanced.wrap [] Balanced.empty
    have : lparen :: prependLparens d' (rparen :: s') = [lparen, rparen] ++ prependLparens d' s' := by
      cases d' with
      | zero =>
        simp [prependLparens]
      | succ k =>
        simp [prependLparens]
        rfl
    -- More direct: construct wrap/append
    exact Balanced.append [lparen, rparen] (prependLparens d' s') h_lp h_bal

theorem checkBalanced_implies_balanced (s : List Paren) (h : checkBalanced s = true) : Balanced s := by
  have h_bf : BalancedFrom s 0 := (checkBalancedAux_iff_balancedFrom s 0).mp h
  have h_res := balancedFrom_implies_balanced s 0 h_bf
  change Balanced (prependLparens 0 s) at h_res
  exact h_res

theorem main_theorem (s : List Paren) : checkBalanced s = true ↔ Balanced s := 
  ⟨fun h => checkBalanced_implies_balanced s h, 
   fun h => balanced_implies_checkBalanced s h⟩
