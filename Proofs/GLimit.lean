import GReal
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import GResults

namespace GP
open Filter Topology

/-- Limit of the explicit lower bound divided by the explicit upper bound. -/
theorem bound_limit :
    Tendsto (fun n => ((9 * pile n + 1 : ℕ) : ℝ) / cap n)
      atTop (nhds ((18 : ℝ) / 17)) := by
  have pos (n : ℕ) : (0 : ℝ) < cap n := by
    exact_mod_cast (show 0 < cap n by unfold cap; omega)
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
    have h := (div_lt_iff₀ (show (0:ℝ) < k + 1 by positivity)).mp hk
    let a := 18*k + 17
    let b := 17*(k+1)
    have hb : (0:ℝ) < b := by unfold b; positivity
    have hya : y < (a:ℝ) / b := by
      apply (lt_div_iff₀ hb).mpr
      unfold a b
      push_cast
      linarith
    obtain ⟨N,hN⟩ := eventual a b (by unfold a b; omega)
    refine eventually_atTop.mpr ⟨N, fun n hn => hya.trans ?_⟩
    apply (div_lt_div_iff₀ hb (pos n)).mpr
    rw [mul_comm _ (b : ℝ)]
    exact_mod_cast hN n hn
  · intro y hy
    refine Eventually.of_forall fun n => lt_of_le_of_lt ?_ hy
    apply (div_le_div_iff₀ (pos n) (by norm_num : (0:ℝ) < 17)).mpr
    have bound : (9 * pile n + 1) * 17 ≤ 18 * cap n := by
      unfold pile cap
      omega
    exact_mod_cast bound

theorem limit_ratio :
    (18 : ℝ) / 17 ≤ liminf (fun n =>
      (targetNumber (demand n) : ℝ) / pebblingNumber n 2) atTop :=
  real_liminf (fun n => pebblingNumber n 2) (fun n => targetNumber (demand n))
    positive (fun n => (split_le n).trans (twice n)) ratio

theorem arbitrary_ratio :
    (18 : ℝ) / 17 ≤ liminf (fun n =>
      (arbitraryNumber n 2 : ℝ) / pebblingNumber n 2) atTop := by
  apply real_liminf (fun n => pebblingNumber n 2) (fun n => arbitraryNumber n 2)
    positive twice
  intro a b h
  obtain ⟨N,hN⟩ := ratio a b h
  exact ⟨N,fun n hn => lt_of_lt_of_le (hN n hn) (Nat.mul_le_mul_left b (split_le n))⟩

theorem improvement : (24 : ℝ) / 23 < 18 / 17 := by norm_num

end GP
