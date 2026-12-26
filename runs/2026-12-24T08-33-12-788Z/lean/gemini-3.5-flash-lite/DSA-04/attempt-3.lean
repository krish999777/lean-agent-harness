inductive BST where
| leaf : BST
| node (val : Nat) (left right : BST) : BST

def bstMem (x : Nat) (t : BST) : Prop :=
  match t with
  | BST.leaf => False
  | BST.node v l r => x = v ∨ bstMem x l ∨ bstMem x r

def ForallBST (P : Nat → Prop) (t : BST) : Prop :=
  match t with
  | BST.leaf => True
  | BST.node v l r => P v ∧ ForallBST P l ∧ ForallBST P r

def IsBST (t : BST) : Prop :=
  match t with
  | BST.leaf => True
  | BST.node v l r =>
    ForallBST (fun y => y < v) l ∧
    ForallBST (fun y => v < y) r ∧
    IsBST l ∧ IsBST r

def bstSearch (x : Nat) (t : BST) : Bool :=
  match t with
  | BST.leaf => false
  | BST.node v l r =>
    if x = v then true
    else if x < v then bstSearch x l
    else bstSearch x r

lemma forall_lt {v : Nat} {t : BST} (h : ForallBST (fun y => y < v) t) {x : Nat} (hm : bstMem x t) : x < v := by
  induction t generalizing x with
  | leaf =>
    cases hm
  | node v' l r ihl ihr =>
    unfold ForallBST at h
    unfold bstMem at hm
    cases h with
    | intro hv' h_rest =>
      cases h_rest with
      | intro hl hr =>
        cases hm with
        | inl heq =>
          rw [heq] at hv'
          exact hv'
        | inr h_or =>
          cases h_or with
          | inl hml =>
            exact ihl hl hml
          | inr hmr =>
            exact ihr hr hmr

lemma forall_gt {v : Nat} {t : BST} (h : ForallBST (fun y => v < y) t) {x : Nat} (hm : bstMem x t) : v < x := by
  induction t generalizing x with
  | leaf =>
    cases hm
  | node v' l r ihl ihr =>
    unfold ForallBST at h
    unfold bstMem at hm
    cases h with
    | intro hv' h_rest =>
      cases h_rest with
      | intro hl hr =>
        cases hm with
        | inl heq =>
          rw [heq] at hv'
          exact hv'
        | inr h_or =>
          cases h_or with
          | inl hml =>
            exact ihl hl hml
          | inr hmr =>
            exact ihr hr hmr

theorem main_theorem (x : Nat) (t : BST) (hIs : IsBST t) : bstSearch x t = true ↔ bstMem x t := by
  induction t generalizing x with
  | leaf =>
    simp [bstSearch, bstMem]
  | node v l r ihl ihr =>
    unfold IsBST at hIs
    simp only [bstSearch, bstMem]
    cases hIs with
    | intro hl_all h_rest =>
      cases h_rest with
      | intro hr_all h_rest2 =>
        cases h_rest2 with
        | intro ih_l_bst ih_r_bst =>
          split
          · rename_i h_eq
            rw [h_eq]
            simp
          · rename_i h_neq
            split
            · rename_i h_lt
              rw [ihl x ih_l_bst]
              constructor
              · intro hml
                exact Or.inr (Or.inl hml)
              · intro hm
                cases hm with
                | inl heq =>
                  exfalso
                  exact h_neq heq
                | inr h_or =>
                  cases h_or with
                  | inl hml => exact hml
                  | inr hmr =>
                    have hltv := forall_gt hr_all hmr
                    omega
            · rename_i h_nlt
              rw [ihr x ih_r_bst]
              constructor
              · intro hmr
                exact Or.inr (Or.inr hmr)
              · intro hm
                cases hm with
                | inl heq =>
                  exfalso
                  exact h_neq heq
                | inr h_or =>
                  cases h_or with
                  | inl hml =>
                    have hltv := forall_lt hl_all hml
                    omega
                  | inr hmr => exact hmr
