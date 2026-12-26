import FSplit
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

namespace FP

variable {n : ℕ} {r : Bool}

/-- A board of packets, each of k physical pebbles. -/
def packets (k : ℕ) (F : Board n r) : Board n r := fun z => k * F z

theorem packet_split (C : Board n r) (m : ℕ) (h : 2*m ≤ size C) :
    ∃ A B : Board n r, A + B = C ∧ m ≤ size A ∧ m ≤ size B := by
  obtain ⟨A,ha,hs⟩ := taking C m (by omega)
  let B : Board n r := fun v => C v - A v
  have eq : A + B = C := by funext v; exact Nat.add_sub_of_le (ha v)
  have he := congrArg size eq
  rw [size_add] at he
  exact ⟨A,B,eq,hs.ge,by omega⟩

theorem packets_le {A B : Board n r} (k : ℕ) (h : A ≤ B) :
    packets k A ≤ packets k B := fun v => Nat.mul_le_mul_left k (h v)

theorem packets_add (k : ℕ) (A B : Board n r) :
    packets k A + packets k B = packets k (A+B) := by
  funext v
  exact (Nat.mul_add _ _ _).symm

theorem budget (k : ℕ) (hk : k = 2 ∨ k = 4) (C : Board n r) :
    size C ≤ k * size (fun v => C v / k) + (k-1)*order n r := by
  have h (v : V n r) (_ : v ∈ Finset.univ) : C v ≤ k * (C v / k) + (k-1) := by
    rcases hk with rfl|rfl <;> omega
  have H := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, graph_order] at H
  rw [Nat.mul_comm (k-1)]
  exact H

theorem two_packets {C : Board n r} (h : half n r ≤ size C) :
    ∃ F : Board n r, packets 2 F ≤ C ∧ 2^(n+1) ≤ size F := by
  have := budget 2 (Or.inl rfl) C
  unfold half at h
  rw [pow_succ]
  exact ⟨fun v => C v / 2,fun v => Nat.mul_div_le _ _,by omega⟩

theorem four_packets {C : Board n r} (h : cap n r ≤ size C) :
    ∃ F : Board n r, packets 4 F ≤ C ∧ 2*2^n ≤ size F := by
  have := budget 4 (Or.inr rfl) C
  unfold cap at h
  exact ⟨fun v => C v / 4,fun v => Nat.mul_div_le _ _,by omega⟩

def Hop (x y : V n r) : Prop := x = y ∨ Adj x y

theorem Hop.refl (x : V n r) : Hop x x := .inl rfl

theorem Hop.move {x y : V n r} {A : Board n r} (h : Hop x y) (a : Can A x) : Can (A+A) y := by
  rcases h with rfl|e
  · exact a.mono (fun _ => Nat.le_add_right _ _)
  · exact .join e le_rfl a a

theorem Hop.pair {x y : V n r} (h : Hop x y) : Can (packets 2 (token x)) y := by
  have e : packets 2 (token x) = token x + token x := by
    funext z; exact two_mul _
  rw [e]
  exact h.move (.here (by simp))

theorem Hop.four {x y z : V n r} (h : Hop x y) (g : Hop y z) :
    Can (packets 4 (token x)) z := by
  have e : packets 4 (token x) = packets 2 (token x) + packets 2 (token x) := by
    funext w; change 4 * token x w = 2 * token x w + 2 * token x w; omega
  rw [e]
  exact g.move h.pair

private theorem from_point {F : Board n r} {k : ℕ} {v dest : V n r} (pos : 0 < F v)
    (a : Can (packets k (token v)) dest) : Can (packets k F) dest := by
  apply a.mono
  apply packets_le
  intro z
  by_cases h : z = v
  · subst z; rw [token_self]; exact pos
  · simp [token,h]

/-- Every packet can put a pebble somewhere on the line. A supply of
    2^d packets suffices, even if they land at different positions. -/
theorem road (d k : ℕ) (F : Board n r) (f : ℕ → V n r)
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
    have solve (G : Board n r) (hg : 2^d ≤ size G) (le : G ≤ F) :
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

end FP
