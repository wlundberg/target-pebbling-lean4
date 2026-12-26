import FLegal

/-!
For any two final arrivals, one source misses both direct lanes.
Charge that source once and all other sources twice. Each delivery
requires two pebbles at a predecessor of weight at least 4·2^n.
-/

namespace FP

variable {n : ℕ} {r : Bool}

private def charge (W : V n r → ℕ) (C : Board n r) : ℕ := ∑ x, W x * C x

private theorem charge_pair {A B C : Board n r} (W : V n r → ℕ) (h : A + B ≤ C) :
    charge W A + charge W B ≤ charge W C := by
  unfold charge
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (h x)

private theorem charge_can {A : Board n r} {v : V n r} (W : V n r → ℕ)
    (ok : ∀ x y : V n r, Adj x y → W y ≤ W x + W x) (h : Can A v) :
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
private noncomputable def factor (s : S) (l : L r) : ℕ :=
  if covers l s then 2 else 4

private theorem factor_bounds (s : S) (l : L r) :
    2 ≤ factor s l ∧ factor s l ≤ 4 := by
  unfold factor
  split <;> decide

private noncomputable def dual (s : S) : V n r → ℕ
  | .inl t => if t = s then 1 else 2
  | .inr (.inl (i,l)) => 2^i.val * factor s l
  | .inr (.inr _) => 4*2^n

set_option maxRecDepth 8192 in
private theorem dual_ok (s : S) : ∀ x y : V n r, Adj x y → dual s y ≤ dual s x + dual s x := by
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
    change 4*2^n ≤ 2^n * factor s l + 2^n * factor s l
    have := Nat.mul_le_mul_left (2^n) (factor_bounds s l).1
    omega
  | back l _ _ =>
    change 2^n * factor s l ≤ 4*2^n + 4*2^n
    have := Nat.mul_le_mul_left (2^n) (factor_bounds s l).2
    omega

/-- All pebbles start at sources according to the given twelve pile sizes. -/
def sourceBoard (n : ℕ) (r : Bool) (u : S → ℕ) : Board n r
  | .inl t => u t
  | .inr _ => 0

private theorem source_size (n : ℕ) (r : Bool) (u : S → ℕ) :
    size (sourceBoard n r u) = ∑ t, u t := by
  simp [size, Fintype.sum_sum_type, sourceBoard]

/-- Every source except the missed one has weight two. -/
private theorem source_charge (n : ℕ) (r : Bool) (s : S) (u : S → ℕ) :
    charge (dual s) (sourceBoard n r u) + u s = 2 * ∑ t, u t := by
  have atSrc (t : S) :
      (if t = s then 1 else 2) * u t + (if t = s then u t else 0) = 2 * u t := by
    split <;> omega
  have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
    rfl (fun t _ => atSrc t)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  simpa [charge, Fintype.sum_sum_type, dual, sourceBoard] using h

private theorem delivery {A : Board n r} {b : Bool} (h0 : A (goal b) = 0)
    (h : Can A (goal b)) :
    ∃ l : L r, endsAt l b ∧ ∀ s, ¬ covers l s → 8 * 2^n ≤ charge (dual s) A := by
  cases h with
  | here h => omega
  | join e h a d =>
    have bound (s : S) := (Nat.add_le_add (charge_can _ (dual_ok s) a)
      (charge_can _ (dual_ok s) d)).trans (charge_pair _ h)
    cases e with
    | top =>
      refine ⟨.inr default, trivial, ?_⟩
      intro s _
      have u := bound s
      simp only [dual] at u
      omega
    | finish l _ he =>
      refine ⟨l,he,?_⟩
      intro s hs
      have u := bound s
      change 2^n * factor s l + 2^n * factor s l ≤ _ at u
      have hf : factor s l = 4 := by simp [factor,hs]
      rw [hf] at u
      omega

/-- The witness may have unequal piles, provided every possible missed
source forces the common charge below the two final moves' joint cost. -/
theorem source_obstruction (n : ℕ) (r : Bool) (u : S → ℕ)
    (poor : ∀ s, 2 * (∑ t, u t) < 16 * 2^n + u s) :
    ¬ Solves (sourceBoard n r u) (demand n r) := by
  intro h
  obtain ⟨A,B,hAB,ha,hb⟩ := solves_pair.mp h
  have hz (b : Bool) : A (goal b) + B (goal b) ≤ 0 := hAB (goal b)
  obtain ⟨l,a,pa⟩ := delivery (by have := hz false; omega) ha
  obtain ⟨m,b,pb⟩ := delivery (by have := hz true; omega) hb
  obtain ⟨s,sl,sm⟩ := miss a b
  have := (Nat.add_le_add (pa s sl) (pb s sm)).trans (charge_pair _ hAB)
  have := source_charge n r s u
  have := poor s
  omega

def pile (n : ℕ) : ℕ := (16 * 2^n - 1) / 23

/-- Uniform piles work at every depth, for both label sets. -/
theorem obstruction (n : ℕ) (r : Bool) :
    ∃ C : Board n r, size C = 12 * pile n ∧ ¬ Solves C (demand n r) := by
  have sum : (∑ _ : S, pile n) = 12 * pile n := by
    simp [S, TP.S]
  refine ⟨sourceBoard n r (fun _ => pile n), (source_size _ _ _).trans sum, ?_⟩
  apply source_obstruction
  intro s
  rw [sum]
  have hp : 0 < (2:ℕ)^n := by positivity
  unfold pile
  omega

/-- The two row classes have six sources each. -/
theorem sharper :
    ∃ C : Board 14 false, size C = 136770 ∧ ¬ Solves C (demand 14 false) := by
  let u : S → ℕ := fun t => if t.2.1 then 11397 else 11398
  have sum : (∑ t, u t) = 136770 := by
    simp [S, TP.S, u, Fintype.sum_prod_type]
  refine ⟨sourceBoard 14 false u, (source_size _ _ _).trans sum, ?_⟩
  apply source_obstruction
  intro s
  rw [sum]
  unfold u
  split <;> decide

end FP
