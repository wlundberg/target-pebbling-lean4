import Mathlib.Order.LiminfLimsup
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

namespace FP
open Filter

/-- Convert the eventual comparison of integer products into a real lower limit. -/
theorem real_liminf (p q : ℕ → ℕ)
    (hpos : ∀ n, 0 < p n) (hupper : ∀ n, q n ≤ 2 * p n)
    (hevent : ∀ a b : ℕ, 23 * a < 24 * b → ∃ N, ∀ n ≥ N, a * p n < b * q n) :
    (24 : ℝ) / 23 ≤ liminf (fun n => (q n : ℝ) / p n) atTop := by
  have pos (n : ℕ) : (0 : ℝ) < p n := by
    exact_mod_cast hpos n
  have bu : IsBoundedUnder (· ≤ ·) atTop (fun n => (q n : ℝ) / p n) :=
    ⟨2, eventually_map.mpr <| Eventually.of_forall fun n => by
      exact (div_le_iff₀ (pos n)).mpr (by exact_mod_cast hupper n)⟩
  have bl : IsBoundedUnder (· ≥ ·) atTop (fun n => (q n : ℝ) / p n) :=
    ⟨0, eventually_map.mpr <| Eventually.of_forall fun n => by
      exact div_nonneg (Nat.cast_nonneg _) (pos n).le⟩
  apply (le_liminf_iff bu.isCoboundedUnder_ge bl).mpr
  intro y hy
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
  have h := (div_lt_iff₀ (show (0:ℝ) < k + 1 by positivity)).mp hk
  let a := 24*k + 23
  let b := 23*(k+1)
  have hb : (0:ℝ) < b := by unfold b; positivity
  have hya : y < (a:ℝ) / b := by
    apply (lt_div_iff₀ hb).mpr
    unfold a b
    push_cast
    linarith
  obtain ⟨N,hN⟩ := hevent a b (by unfold a b; omega)
  refine eventually_atTop.mpr ⟨N, fun n hn => hya.trans ?_⟩
  apply (div_lt_div_iff₀ hb (pos n)).mpr
  rw [mul_comm (q n : ℝ)]
  exact_mod_cast hN n hn

end FP

