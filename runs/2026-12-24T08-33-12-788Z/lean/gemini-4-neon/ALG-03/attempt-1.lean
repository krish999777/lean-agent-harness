inductive Sorted : List Nat → Prop where
  | nil : Sorted []
  | single (a : Nat) : Sorted [a]
  | cons (a b : Nat) (l : List Nat) : a ≤ b → Sorted (b :: l) → Sorted (a :: b :: l)

def countElem (v : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = v then 1 else 0) + countElem v xs

def merge : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys =>
    if x ≤ y then
      x :: merge xs (y :: ys)
    else
      y :: merge (x :: xs) ys

private def LeHead (a : Nat) : List Nat → Prop
  | [] => True
  | b :: _ => a ≤ b

private theorem sorted_cons {a : Nat} : ∀ {l : List Nat}, LeHead a l → Sorted l → Sorted (a :: l)
  | [], _, _ => Sorted.single a
  | b :: l', hle, hs => Sorted.cons a b l' hle hs

private theorem sorted_tail {a : Nat} : ∀ {l : List Nat}, Sorted (a :: l) → Sorted l
  | [], Sorted.single _ => Sorted.nil
  | _ :: _, Sorted.cons _ _ _ _ hs' => hs'

private theorem sorted_leHead {a : Nat} : ∀ {l : List Nat}, Sorted (a :: l) → LeHead a l
  | [], Sorted.single _ => True.intro
  | _ :: _, Sorted.cons _ _ _ hle _ => hle

private theorem nat_le_total : ∀ (a b : Nat), a ≤ b ∨ b ≤ a
  | 0, _ => Or.inl (Nat.zero_le _)
  | _, 0 => Or.inr (Nat.zero_le _)
  | a + 1, b + 1 =>
    match nat_le_total a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

private theorem nat_le_of_not_le {a b : Nat} (h : ¬ a ≤ b) : b ≤ a :=
  match nat_le_total a b with
  | Or.inl hab => absurd hab h
  | Or.inr hba => hba

private theorem leHead_merge {a : Nat} :
    ∀ {xs ys : List Nat}, LeHead a xs → LeHead a ys → LeHead a (merge xs ys)
  | [], ys, _, hy => by
    simp only [merge]
    exact hy
  | x :: xs, [], hx, _ => by
    simp only [merge]
    exact hx
  | x :: xs, y :: ys, hx, hy => by
    simp only [merge]
    split
    · exact hx
    · exact hy

private theorem merge_sorted (xs : List Nat) :
    ∀ (ys : List Nat), Sorted xs → Sorted ys → Sorted (merge xs ys) := by
  induction xs with
  | nil =>
    intro ys _ hys
    simp only [merge]
    exact hys
  | cons x xs ihx =>
    intro ys hxs
    induction ys with
    | nil =>
      intro _
      simp only [merge]
      exact hxs
    | cons y ys ihy =>
      intro hys
      simp only [merge]
      split
      · rename_i hle
        exact sorted_cons (leHead_merge (sorted_leHead hxs) hle) (ihx (y :: ys) (sorted_tail hxs) hys)
      · rename_i hnot
        have hle : y ≤ x := nat_le_of_not_le hnot
        exact sorted_cons (leHead_merge hle (sorted_leHead hys)) (ihy (sorted_tail hys))

private theorem countElem_nil (v : Nat) : countElem v [] = 0 := rfl

private theorem countElem_cons (v x : Nat) (xs : List Nat) :
    countElem v (x :: xs) = (if x = v then 1 else 0) + countElem v xs := rfl

private theorem nat_add_left_comm (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]

private theorem countElem_merge (v : Nat) (xs : List Nat) :
    ∀ (ys : List Nat), countElem v (merge xs ys) = countElem v xs + countElem v ys := by
  induction xs with
  | nil =>
    intro ys
    simp only [merge]
    rw [countElem_nil, Nat.zero_add]
  | cons x xs ihx =>
    intro ys
    induction ys with
    | nil =>
      simp only [merge]
      rw [countElem_nil, Nat.add_zero]
    | cons y ys ihy =>
      simp only [merge]
      split
      · rw [countElem_cons v x (merge xs (y :: ys)), ihx (y :: ys), countElem_cons v x xs, ← Nat.add_assoc]
      · rw [countElem_cons v y (merge (x :: xs) ys), ihy, countElem_cons v y ys, nat_add_left_comm]

theorem main_theorem :
    ∀ (xs ys : List Nat), Sorted xs → Sorted ys →
      Sorted (merge xs ys) ∧ ∀ v, countElem v (merge xs ys) = countElem v xs + countElem v ys := by
  intro xs ys hxs hys
  exact ⟨merge_sorted xs ys hxs hys, fun v => countElem_merge v xs ys⟩
