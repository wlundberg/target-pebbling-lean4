import CoreGraph
namespace TP

private instance decCovers (l : L) (s : S) : Decidable (covers l s) := by
  rcases l with ⟨b,p⟩ | t
  · exact inferInstanceAs (Decidable (fits b p s))
  · exact inferInstanceAs (Decidable (s = t))

private instance decEnds (l : L) (b : Bool) : Decidable (endsAt l b) := by
  rcases l with ⟨a,p⟩ | t
  · exact inferInstanceAs (Decidable (a = b))
  · exact isTrue trivial

set_option maxHeartbeats 1000000 in
private theorem countSrc : ∀ s : S, (∑ l : L, if covers l s then 1 else 0 : ℕ) = 33 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem countGoal : ∀ b : Bool, (∑ l : L, if endsAt l b then 1 else 0 : ℕ) = 36 := by
  decide +kernel

private def lowerHits : L → ℕ
 | .inl _ => 8
 | .inr _ => 1
private def upperHits : L → ℕ
 | .inl _ => 1
 | .inr _ => 2

set_option maxHeartbeats 1000000 in
private theorem countCover : ∀ l : L, (∑ s : S, if covers l s then 1 else 0 : ℕ) = lowerHits l := by
  decide +kernel
set_option maxHeartbeats 1000000 in
private theorem countEnds : ∀ l : L, (∑ b : Bool, if endsAt l b then 1 else 0 : ℕ) = upperHits l := by
  decide +kernel

private theorem clique {α : Type} [Fintype α] [DecidableEq α] (x : α) :
    (∑ y : α, if x = y then 0 else 1 : ℕ) = Fintype.card α - 1 := by
  have eq : (∑ y : α, if x = y then 0 else 1 : ℕ) + (∑ y : α, if x = y then 1 else 0 : ℕ) =
      Fintype.card α := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_const_nat (m := 1) _ |>.trans
    · simp
    · intro y _
      split <;> simp
  rw [Fintype.sum_ite_eq] at eq
  omega

open scoped Classical in
noncomputable def link (x y : V) : ℕ := if Adj x y then 1 else 0

noncomputable def degree (x : V) : ℕ := ∑ y, link x y

private theorem links (x y : V) (m : ℕ) (h : Adj x y → m = 1) (k : ¬ Adj x y → m = 0) :
    link x y = m := by
  unfold link
  split
  · exact (h ‹_›).symm
  · exact (k ‹_›).symm

private theorem ss (s t : S) : link (src s) (src t) = if s = t then 0 else 1 := by
  apply links
  · intro h
    cases h with | bottom _ _ e => simp [e]
  · intro h
    by_cases e : s = t
    · simp [e]
    · exact (h (.bottom s t e)).elim

private theorem si (s : S) (i : Fin 15) (l : L) :
    link (src s) (site i l) = if i = 0 then (if covers l s then 1 else 0) else 0 := by
  apply links
  · intro h
    cases h with | start _ _ e => simp [e]
  · intro h
    by_cases e : i = 0
    · subst i
      have c : ¬ covers l s := fun z => h (.start _ _ z)
      simp [c]
    · simp [e]

private theorem sg (s : S) (b : Bool) : link (src s) (goal b) = 0 := by
  apply links
  · intro h; cases h
  · intros; rfl

private theorem splitDegree (x : V) :
    degree x = (∑ t, link x (src t)) + ((∑ i, ∑ l, link x (site i l)) + ∑ b, link x (goal b)) := by
  unfold degree
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type (α₁ := Fin 15)]

theorem degree_src (s : S) : degree (src s) = 44 := by
  rw [splitDegree]
  simp only [ss, si, sg, clique, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq', countSrc]
  simp [S]

private theorem link_symm (x y : V) : link x y = link y x := by
  have eq : Adj x y ↔ Adj y x := ⟨Adj.symm, Adj.symm⟩
  unfold link
  by_cases a : Adj x y
  · simp [a,eq.mp a]
  · have b : ¬ Adj y x := fun h => a (eq.mpr h)
    simp [a,b]

private theorem gg (b c : Bool) : link (goal b) (goal c) = if b = c then 0 else 1 := by
  apply links
  · intro h
    cases h with | top _ _ e => simp [e]
  · intro h
    by_cases e : b = c
    · simp [e]
    · exact (h (.top b c e)).elim

private theorem gi (b : Bool) (i : Fin 15) (l : L) :
    link (goal b) (site i l) = if i = 14 then (if endsAt l b then 1 else 0) else 0 := by
  apply links
  · intro h
    cases h with | back _ _ e => simp [e]
  · intro h
    by_cases e : i = 14
    · subst i
      have c : ¬ endsAt l b := fun z => h (.back _ _ z)
      simp [c]
    · simp [e]

private theorem gs (b : Bool) (s : S) : link (goal b) (src s) = 0 := by
  rw [link_symm, sg]

theorem degree_goal (b : Bool) : degree (goal b) = 37 := by
  rw [splitDegree]
  simp only [gs, gi, gg, clique, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq', countGoal]
  simp

private theorem ii (i j : Fin 15) (l m : L) :
    link (site i l) (site j m) =
      if i = j then (if l = m then 0 else 1)
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then (if l = m then 1 else 0) else 0 := by
  apply links
  · intro h
    cases h with
    | side _ _ _ e => simp [e]
    | up _ _ _ e | down _ _ _ e => simp [e, show i ≠ j by omega]
  · intro h
    by_cases a : i = j
    · subst j
      by_cases e : l = m
      · simp [e]
      · exact (h (.side _ _ _ e)).elim
    by_cases e : l = m
    · subst m
      have u : i.val + 1 ≠ j.val := fun e => h (.up _ _ _ e)
      have d : j.val + 1 ≠ i.val := fun e => h (.down _ _ _ e)
      simp [u,d,a]
    · simp [a,e]

private def innerLinks (i j : Fin 15) : ℕ :=
  if i = j then 59 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

private theorem innerDegree (i j : Fin 15) (l : L) :
    (∑ m : L, link (site i l) (site j m)) = innerLinks i j := by
  simp only [ii, Finset.sum_ite_irrel, clique, Fintype.sum_ite_eq, Finset.sum_const_zero]
  have h : Fintype.card L = 60 := by simp [L,Choice,S]
  rw [h]; rfl

private theorem innerCount : ∀ i : Fin 15,
    (∑ j, innerLinks i j) = if i = 0 ∨ i = 14 then 60 else 61 := by
  decide +kernel

private theorem isrc (i : Fin 15) (l : L) (s : S) :
    link (site i l) (src s) = if i = 0 then (if covers l s then 1 else 0) else 0 := by
  rw [link_symm, si]

private theorem igoal (i : Fin 15) (l : L) (b : Bool) :
    link (site i l) (goal b) = if i = 14 then (if endsAt l b then 1 else 0) else 0 := by
  rw [link_symm, gi]

def siteDegree (i : Fin 15) (l : L) : ℕ :=
  if i = 0 then (match l with | .inl _ => 68 | .inr _ => 61)
  else if i = 14 then (match l with | .inl _ => 61 | .inr _ => 62)
  else 61

theorem degree_site (i : Fin 15) (l : L) : degree (site i l) = siteDegree i l := by
  rw [splitDegree]
  simp only [innerDegree, innerCount, isrc, igoal, Finset.sum_ite_irrel,
    Finset.sum_const_zero, countCover, countEnds]
  by_cases h : i = 0
  · subst i; cases l <;> rfl
  by_cases k : i = 14
  · subst i; cases l <;> rfl
  simp [siteDegree,h,k]

private def layerDegree (i : Fin 15) := if i = 0 then 3996 else if i = 14 then 3672 else 3660

private theorem layerCount (i : Fin 15) : (∑ l, degree (site i l)) = layerDegree i := by
  rw [Fintype.sum_sum_type]
  by_cases h : i = 0
  · subst i; simp [degree_site,siteDegree,layerDegree,S,Choice]
  by_cases k : i = 14
  · subst i; simp [degree_site,siteDegree,layerDegree,S,Choice]
  simp [degree_site,siteDegree,layerDegree,S,Choice,h,k]

private theorem layerTotal : (∑ i, layerDegree i) = 55248 := by decide +kernel

private theorem splitTotal (f : V → ℕ) :
    (∑ x, f x) = (∑ s, f (src s)) + ((∑ i, ∑ l, f (site i l)) + ∑ b, f (goal b)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type (α₁ := Fin 15)]

/-- Each edge contributes once at each of its two distinct ends. -/
theorem edge_count : (∑ x, degree x) = 2*27925 := by
  simp only [splitTotal degree, layerCount,layerTotal,degree_src,degree_goal]
  simp [S]


end TP
