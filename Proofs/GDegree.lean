import GCore

/-! Counting oriented adjacencies, with one contribution from each end of an edge.
The two incidence counts are independent of the number of interior layers. -/
namespace GP
variable {n : ℕ}

private instance decCovers (l : L) (s : S) : Decidable (covers l s) := by
  rcases l with ⟨b,p⟩ | t
  · cases b
    · exact inferInstanceAs (Decidable (s.1 ≠ p))
    · exact inferInstanceAs (Decidable (s.2 ≠ p))
  · exact inferInstanceAs (Decidable (s.1 ≠ t ∧ s.2 ≠ t))

private instance decEnds (l : L) (b : Bool) : Decidable (endsAt l b) := by
  rcases l with ⟨a,p⟩ | t
  · exact inferInstanceAs (Decidable (a = b))
  · exact isTrue trivial

private theorem bottom_total : (∑ s : S, ∑ l : L, if covers l s then 1 else 0 : ℕ) = 48 := by
  decide +kernel

private theorem top_total : (∑ b : Bool, ∑ l : L, if endsAt l b then 1 else 0 : ℕ) = 12 := by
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
noncomputable def link (x y : V n) : ℕ := if Adj x y then 1 else 0

noncomputable def degree (x : V n) : ℕ := ∑ y, link x y

private theorem links (x y : V n) (m : ℕ) (h : Adj x y → m = 1) (k : ¬ Adj x y → m = 0) :
    link x y = m := by
  unfold link
  split
  · exact (h ‹_›).symm
  · exact (k ‹_›).symm

private theorem ss (s t : S) : link (src s : V n) (src t) = if s = t then 0 else 1 := by
  apply links
  · intro h
    cases h with | bottom _ _ e => simp [e]
  · intro h
    by_cases e : s = t
    · simp [e]
    · exact (h (.bottom s t e)).elim

private theorem si (s : S) (i : Fin (n+1)) (l : L) :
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

private theorem sg (s : S) (b : Bool) : link (src s : V n) (goal b) = 0 := by
  apply links
  · intro h; cases h
  · intros; rfl

private theorem splitDegree (x : V n) :
    degree x = (∑ t, link x (src t)) + ((∑ i, ∑ l, link x (site i l)) + ∑ b, link x (goal b)) := by
  unfold degree
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type (α₁ := Fin (n+1))]

private theorem link_symm (x y : V n) : link x y = link y x := by
  have eq : Adj x y ↔ Adj y x := ⟨Adj.symm, Adj.symm⟩
  unfold link
  by_cases a : Adj x y
  · simp [a,eq.mp a]
  · have b : ¬ Adj y x := fun h => a (eq.mpr h)
    simp [a,b]

private theorem gg (b c : Bool) : link (goal b : V n) (goal c) = if b = c then 0 else 1 := by
  apply links
  · intro h
    cases h with | top _ _ e => simp [e]
  · intro h
    by_cases e : b = c
    · simp [e]
    · exact (h (.top b c e)).elim

private theorem gi (b : Bool) (i : Fin (n+1)) (l : L) :
    link (goal b) (site i l) = if i = Fin.last n then (if endsAt l b then 1 else 0) else 0 := by
  apply links
  · intro h
    cases h with | back _ _ e => simp [e]
  · intro h
    by_cases e : i = Fin.last n
    · subst i
      have c : ¬ endsAt l b := fun z => h (.back _ _ z)
      simp [c]
    · simp [e]

private theorem gs (b : Bool) (s : S) : link (goal b : V n) (src s) = 0 := by
  rw [link_symm, sg]

private theorem ii (i j : Fin (n+1)) (l m : L) :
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

private theorem innerDegree (i j : Fin (n+1)) (l : L) :
    (∑ m : L, link (site i l) (site j m)) =
      (if i = j then 8 else 0) +
      (if i.val + 1 = j.val then 1 else 0) +
      (if j.val + 1 = i.val then 1 else 0) := by
  simp only [ii, Finset.sum_ite_irrel, clique, Fintype.sum_ite_eq, Finset.sum_const_zero]
  have h : Fintype.card L = 9 := by simp [L]
  rw [h]
  split_ifs <;> omega

private theorem next (i : Fin (n+1)) :
    (∑ j : Fin (n+1), if i.val + 1 = j.val then 1 else 0 : ℕ) +
      (if i = Fin.last n then 1 else 0) = 1 := by
  by_cases h : i = Fin.last n
  · have no : ∀ j : Fin (n+1), i.val + 1 ≠ j.val := by
      intro j
      simp only [h,Fin.val_last]
      omega
    simp only [no]
    simp [h]
  · have lt : i.val + 1 < n+1 := by
      have neq : i.val ≠ n := fun e => h (Fin.ext e)
      omega
    let k : Fin (n+1) := ⟨i.val + 1, lt⟩
    have eq : ∀ j : Fin (n+1), i.val + 1 = j.val ↔ k = j := fun j => show k.val = j.val ↔ k = j from Fin.ext_iff.symm
    simp [eq,h]

private theorem next_count (n : ℕ) :
    (∑ i : Fin (n+1), ∑ j : Fin (n+1), if i.val + 1 = j.val then 1 else 0 : ℕ) = n := by
  have E := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun (i : Fin (n+1)) _ => next i)
  rw [Finset.sum_add_distrib] at E
  simpa using E

private theorem allInner (n : ℕ) :
    (∑ i : Fin (n+1), ∑ l : L, ∑ j : Fin (n+1), ∑ m : L, link (site i l) (site j m)) =
      72 * (n + 1) + 18*n := by
  have back : (∑ i : Fin (n+1), ∑ j : Fin (n+1), if j.val + 1 = i.val then 1 else 0 : ℕ) = n := by
    rw [Finset.sum_comm]
    exact next_count n
  have count : Fintype.card L = 9 := by simp [L]
  simp only [innerDegree, Finset.sum_const, Finset.card_univ, count, smul_eq_mul]
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Fintype.sum_ite_eq, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,next_count,back]
  omega

private theorem lowerIncidences (n : ℕ) :
    (∑ s : S, ∑ i : Fin (n+1), ∑ l : L, link (src s) (site i l)) = 48 := by
  simp only [si, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq', bottom_total]

private theorem upperIncidences (n : ℕ) :
    (∑ b : Bool, ∑ i : Fin (n+1), ∑ l : L, link (goal b) (site i l)) = 12 := by
  simp only [gi, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq', top_total]

private theorem lowerReverse (n : ℕ) :
    (∑ i : Fin (n+1), ∑ l : L, ∑ s : S, link (site i l) (src s)) = 48 := by
  simp_rw [fun (i : Fin (n+1)) (l : L) (s : S) => link_symm (site i l) (src s)]
  rw [← lowerIncidences n, Finset.sum_comm (f := fun s i => ∑ l, link (src s) (site i l))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

private theorem upperReverse (n : ℕ) :
    (∑ i : Fin (n+1), ∑ l : L, ∑ b : Bool, link (site i l) (goal b)) = 12 := by
  simp_rw [fun (i : Fin (n+1)) (l : L) (b : Bool) => link_symm (site i l) (goal b)]
  rw [← upperIncidences n, Finset.sum_comm (f := fun b i => ∑ l, link (goal b) (site i l))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

private theorem splitTotal (f : V n → ℕ) :
    (∑ x, f x) = (∑ s, f (src s)) + ((∑ i, ∑ l, f (site i l)) + ∑ b, f (goal b)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type (α₁ := Fin (n+1))]

/-- Every edge has two distinct ends.  The formula counts both orientations. -/
theorem edge_count (n : ℕ) : (∑ x : V n, degree x) = 2 * (45*(n+1)+88) := by
  rw [splitTotal]
  simp only [splitDegree, Finset.sum_add_distrib, allInner, lowerIncidences, upperIncidences,
    lowerReverse, upperReverse, ss, gg, sg, gs, clique, Finset.sum_const_zero]
  simp [S]
  omega

theorem edge_count_8 : (∑ x : V 8, degree x) = 2 * 493 := edge_count 8

end GP

#print axioms GP.edge_count
