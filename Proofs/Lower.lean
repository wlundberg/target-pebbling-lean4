import Miss

/-!
For any two final arrivals, one source misses both direct lanes.
Charge that source once and all other sources twice. Each delivery
requires two pebbles at a predecessor of weight at least 65536.
-/

namespace TP

private def charge (W : V → ℕ) (C : Board) : ℕ := ∑ x, W x * C x

private theorem charge_pair {A B C : Board} (W : V → ℕ) (h : A + B ≤ C) :
    charge W A + charge W B ≤ charge W C := by
  unfold charge
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (h x)

private theorem charge_can {A : Board} {v : V} (W : V → ℕ)
    (ok : ∀ x y, Adj x y → W y ≤ W x + W x) (h : Can A v) :
    W v ≤ charge W A := by
  induction h with
  | @here C x hx =>
    calc
      W x ≤ W x * C x := by simpa using Nat.mul_le_mul_left (W x) hx
      _ ≤ charge W C := Finset.single_le_sum (f := fun z => W z * C z)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  | @join A B C x y e h _ _ ihA ihB =>
    exact (ok x y e).trans ((Nat.add_le_add ihA ihB).trans (charge_pair W h))

open scoped Classical in
private noncomputable def factor (s : S) (l : L) : ℕ :=
  if covers l s then 2 else 4

private theorem factor_bounds (s : S) (l : L) :
    2 ≤ factor s l ∧ factor s l ≤ 4 := by
  unfold factor
  split <;> decide

private noncomputable def dual (s : S) : V → ℕ
  | .inl t => if t = s then 1 else 2
  | .inr (.inl (i,l)) => 2^i.val * factor s l
  | .inr (.inr _) => 65536

set_option maxRecDepth 8192 in
private theorem dual_ok (s : S) : ∀ x y, Adj x y → dual s y ≤ dual s x + dual s x := by
  intro x y e
  cases e with
  | bottom u v _ =>
    simp only [dual]
    split_ifs <;> decide
  | top => simp [dual]
  | side i l m _ =>
    change 2^i.val * factor s m ≤ 2^i.val * factor s l + 2^i.val * factor s l
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    have := factor_bounds s l
    have := factor_bounds s m
    omega
  | start t l h =>
    simp only [dual, Fin.val_zero, pow_zero, one_mul]
    by_cases he : t = s
    · subst t
      simp [factor,h]
    · simpa [he] using (factor_bounds s l).2
  | ret t l _ =>
    simp only [dual, Fin.val_zero, pow_zero, one_mul]
    have := factor_bounds s l
    split <;> omega
  | up i j l h =>
    simp only [dual, ← h, pow_succ]
    exact le_of_eq (by ring)
  | down i j l h =>
    simp only [dual, ← h, pow_succ]
    have : 2^i.val * 2 * factor s l = 2^i.val * factor s l + 2^i.val * factor s l := by ring
    rw [this]
    omega
  | finish l _ _ =>
    change 65536 ≤ 16384 * factor s l + 16384 * factor s l
    have := factor_bounds s l
    omega
  | back l _ _ =>
    change 16384 * factor s l ≤ 65536 + 65536
    have := factor_bounds s l
    omega

private theorem charge_bad (s : S) : charge (dual s) bad = 257600 := by
  have count : Fintype.card S = 12 := by simp [S]
  have atSrc (t : S) : dual s (src t) * bad (src t) +
      (if t = s then 11200 else 0) = 22400 := by
    simp only [dual, bad]
    split <;> decide
  have H := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
    rfl (fun t _ => atSrc t)
  simp only [Finset.sum_add_distrib] at H
  simp [count] at H
  unfold charge
  rw [Fintype.sum_sum_type]
  simp only [bad, mul_zero, Finset.sum_const_zero, add_zero]
  unfold src at H
  simp only [bad] at H
  omega

set_option maxRecDepth 8192 in
private theorem delivery {A : Board} {b : Bool} (h0 : A (goal b) = 0)
    (h : Can A (goal b)) : ∃ l, endsAt l b ∧ ∀ s, ¬ covers l s → 131072 ≤ charge (dual s) A := by
  cases h with
  | here h => omega
  | join e h a d =>
    have bound (s : S) := (Nat.add_le_add (charge_can _ (dual_ok s) a)
      (charge_can _ (dual_ok s) d)).trans (charge_pair _ h)
    cases e with
    | top =>
      refine ⟨.inr default, trivial, ?_⟩
      intro s _
      simpa only [dual, Nat.reduceAdd] using bound s
    | finish l _ he =>
      refine ⟨l,he,?_⟩
      intro s hs
      have u := bound s
      simp only [dual] at u
      change 16384 * factor s l + 16384 * factor s l ≤ _ at u
      have hf : factor s l = 4 := by simp [factor,hs]
      rw [hf] at u
      omega

theorem lower
    (A B : Board) (h : A + B ≤ bad) (ha : Can A (goal false)) (hb : Can B (goal true)) :
    False := by
  have hz (b : Bool) : A (goal b) + B (goal b) ≤ 0 := h (goal b)
  obtain ⟨l,a,pa⟩ := delivery (by have := hz false; omega) ha
  obtain ⟨m,b,pb⟩ := delivery (by have := hz true; omega) hb
  obtain ⟨s,sl,sm⟩ := miss a b
  have H := (Nat.add_le_add (pa s sl) (pb s sm)).trans (charge_pair _ h)
  rw [charge_bad] at H
  omega

end TP
#print axioms TP.lower
