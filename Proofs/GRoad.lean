import GSplit
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

namespace GP

variable {n : ℕ}

/-- A board of packets, with k(v) physical pebbles per packet at v. -/
def packets (k : Board n) (F : Board n) : Board n := fun z => k z * F z

theorem packet_split (C : Board n) (m : ℕ) (h : 2*m ≤ size C) :
    ∃ A B : Board n, A + B = C ∧ m ≤ size A ∧ m ≤ size B := by
  obtain ⟨A,ha,hs⟩ := taking C m (by omega)
  let B : Board n := fun v => C v - A v
  have eq : A + B = C := by funext v; exact Nat.add_sub_of_le (ha v)
  have he := congrArg size eq
  rw [size_add] at he
  exact ⟨A,B,eq,hs.ge,by omega⟩

theorem packets_le {A B : Board n} (k : Board n) (h : A ≤ B) :
    packets k A ≤ packets k B := fun v => Nat.mul_le_mul_left (k v) (h v)

theorem packets_add (k : Board n) (A B : Board n) :
    packets k A + packets k B = packets k (A+B) := by
  funext v
  exact (Nat.mul_add _ _ _).symm

/-- Pairs suffice for every end route. -/
def pairCost : Board n := fun _ => 2

/-- To enter a specified interior lane, use one hop from an interior site
    and up to two hops from either end. -/
def laneCost : Board n
  | .inl _ => 4
  | .inr (.inl _) => 2
  | .inr (.inr _) => 4

theorem two_packets {C : Board n} (h : cap n ≤ size C) :
    ∃ F : Board n, packets pairCost F ≤ C ∧ 2*2^(n+1) ≤ size F := by
  let F : Board n := fun v => C v / 2
  have residual (v : V n) (_ : v ∈ Finset.univ) : C v ≤ 2 * F v + 1 := by
    unfold F
    omega
  have H := Finset.sum_le_sum residual
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, graph_order, smul_eq_mul, mul_one] at H
  change size C ≤ 2 * size F + order n at H
  unfold order at H
  unfold cap at h
  refine ⟨F,fun v => Nat.mul_div_le _ _,?_⟩
  rw [pow_succ]
  omega

/-- One leftover per interior site and at most three at each of the
    eleven end vertices. Integer rounding saves three pebbles. -/
theorem lane_packets {C : Board n} (h : cap n ≤ size C) :
    ∃ F : Board n, packets laneCost F ≤ C ∧ 2*2^n ≤ size F := by
  let F : Board n := fun v => C v / laneCost v
  have residual (v : V n) (_ : v ∈ Finset.univ) :
      C v ≤ 4 * F v + (laneCost v - 1) := by
    rcases v with s | p | b <;> simp only [F,laneCost] <;> omega
  have H := Finset.sum_le_sum residual
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at H
  have waste : (∑ v : V n, (laneCost v - 1)) = 9*(n+1) + 33 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [laneCost, S, L]
    omega
  rw [waste] at H
  change size C ≤ 4 * size F + (9*(n+1)+33) at H
  unfold cap at h
  exact ⟨F,fun v => Nat.mul_div_le _ _,by omega⟩

def Hop (x y : V n) : Prop := x = y ∨ Adj x y

theorem Hop.refl (x : V n) : Hop x x := .inl rfl

theorem Hop.move {x y : V n} {A : Board n} (h : Hop x y) (a : Can A x) : Can (A+A) y := by
  rcases h with rfl|e
  · exact a.mono (fun _ => Nat.le_add_right _ _)
  · exact .join e le_rfl a a

theorem Hop.pair {x y : V n} (h : Hop x y) : Can (packets pairCost (token x)) y := by
  have e : packets pairCost (token x) = token x + token x := by
    funext z; exact two_mul (token x z)
  rw [e]
  exact h.move (.here (by simp))

theorem Hop.four {x y z : V n} (h : Hop x y) (g : Hop y z) :
    Can (packets (fun _ => 4) (token x)) z := by
  have e : packets (fun _ => 4) (token x) = packets pairCost (token x) + packets pairCost (token x) := by
    funext w; change 4 * token x w = 2 * token x w + 2 * token x w; omega
  rw [e]
  exact g.move h.pair

theorem packets_token {k m : Board n} {v : V n} (h : k v = m v) :
    packets k (token v) = packets m (token v) := by
  funext u
  by_cases e : u = v
  · subst u; simp only [packets,h]
  · simp [packets,token,e]

private theorem from_point {F : Board n} {k : Board n} {v dest : V n} (pos : 0 < F v)
    (a : Can (packets k (token v)) dest) : Can (packets k F) dest := by
  apply a.mono
  apply packets_le
  intro z
  by_cases h : z = v
  · subst z; rw [token_self]; exact pos
  · simp [token,h]

/-- Every packet can put a pebble somewhere on the line. A supply of
    2^d packets suffices, even if they land at different positions. -/
theorem road (d : ℕ) (k : Board n) (F : Board n) (f : ℕ → V n)
    (path : ∀ i < d, Adj (f (i+1)) (f i))
    (h : 2^d ≤ size F)
    (land : ∀ v, 0 < F v → ∃ j ≤ d, Can (packets k (token v)) (f j)) :
    Can (packets k F) (f 0) := by
  induction d generalizing F f with
  | zero =>
    have ex : ∃ v, 0 < F v := by
      by_contra! hh
      have hzero : size F = 0 := Finset.sum_eq_zero fun v _ => Nat.eq_zero_of_le_zero (hh v)
      omega
    obtain ⟨v,hv⟩ := ex
    obtain ⟨j,hj,hc⟩ := land v hv
    have := Nat.eq_zero_of_le_zero hj
    subst j
    exact from_point hv hc
  | succ d ih =>
    by_cases early : ∃ v, 0 < F v ∧ Can (packets k (token v)) (f 0)
    · obtain ⟨_,hv,hc⟩ := early
      exact from_point hv hc
    have solve (G : Board n) (hg : 2^d ≤ size G) (le : G ≤ F) :
        Can (packets k G) (f 1) := by
      apply ih G (fun i => f (i+1)) (fun i hi => path (i+1) (by omega)) hg
      intro v pos
      have hv := pos.trans_le (le v)
      obtain ⟨j,hj,hc⟩ := land v hv
      cases j with
      | zero => exact (early ⟨v,hv,hc⟩).elim
      | succ j => exact ⟨j,by omega,hc⟩
    rw [pow_succ'] at h
    obtain ⟨A,B,eq,hA,hB⟩ := packet_split F _ h
    have ha : A ≤ F := eq ▸ (show A ≤ A+B from fun _ => Nat.le_add_right _ _)
    have hb : B ≤ F := eq ▸ (show B ≤ A+B from fun _ => Nat.le_add_left _ _)
    exact .join (path 0 (by omega)) (by rw [packets_add,eq]) (solve A hA ha) (solve B hB hb)

end GP
