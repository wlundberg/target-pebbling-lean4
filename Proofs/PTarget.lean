import PGrid
import PTwelve

/-! Universal versions of the four predictions, and the supremum in Question 7.2.
The lower bound does not determine the exact supremum. -/
namespace GP.Game
open Filter

theorem grid_failure (n : ℕ) (hn : 8 ≤ n) :
    ¬ Equality (@GP.Adj n) ∧ ¬ Fixed (@GP.Adj n) ∧
    ¬ Weak (@GP.Adj n) ∧ ¬ Strong (@GP.Adj n) := by
  have fail : ¬ Equality (@GP.Adj n) := by
    intro h
    have e := h 2 (by decide)
    rw [demands,stack_prices] at e
    exact (GP.four n hn).1.ne e.symm
  obtain ⟨eq,fx,st⟩ := equivalent (valid n)
  have w := mt eq.mpr fail
  exact ⟨fail,mt fx.mp w,w,mt st w⟩

theorem twelve_failure (n : ℕ) (r : Bool) (hn : 13 ≤ n) :
    ¬ Equality (@FP.Adj n r) ∧ ¬ Fixed (@FP.Adj n r) ∧
    ¬ Weak (@FP.Adj n r) ∧ ¬ Strong (@FP.Adj n r) := by
  have fail : ¬ Equality (@FP.Adj n r) := by
    intro h
    have e := h 2 (by decide)
    rw [Twelve.demands,Twelve.stack_prices] at e
    exact (FP.four n r hn).1.ne e.symm
  obtain ⟨eq,fx,st⟩ := equivalent (Twelve.valid n r)
  have w := mt eq.mpr fail
  exact ⟨fail,mt fx.mp w,w,mt st w⟩

/-- The example in the abstract, directly in terms of ordinary move sequences. -/
theorem example92 :
    ∃ (α : Type) (i : Fintype α) (E : α → α → Prop) (x y : α) (C : Config α),
      @Fintype.card α i = 92 ∧ Valid E ∧ x ≠ y ∧
      (∀ A : Config α, 2159 ≤ @mass α i A → ∀ v, Meets E A (pileAt 2 v)) ∧
      @mass α i C = 2160 ∧ ¬ Meets E C (unitAt x + unitAt y) ∧
      @stacked α i E 2 ≤ 2159 ∧ 2161 ≤ @price α i E (unitAt x + unitAt y) := by
  have units (v : GP.V 8) : unitAt v = GP.token v := by
    funext w
    by_cases h : w = v <;> simp [unitAt,GP.token,h]
  refine ⟨GP.V 8,inferInstance,GP.Adj,GP.goal false,GP.goal true,GP.losing,
    GP.graph_order 8,valid 8,by simp [GP.goal],?_,GP.losing_board.1,?_,?_,?_⟩
  · intro A h v
    exact (price_spec (valid 8) _ _).mp
      (((stack_max (valid 8) 2).1 v).trans (by rw [stack_prices]; exact GP.two_upper 8)) A h
  · rw [agrees,units,units]
    exact GP.losing_board.2
  · rw [stack_prices]
    exact GP.two_upper 8
  · rw [prices,units,units]
    exact GP.lower 8

/-- All four universal conjectures, with the same graph as counterexample. -/
theorem refutation :
    (¬ ∀ (α : Type) [Fintype α] (E : α → α → Prop), Valid E → Equality E) ∧
    (¬ ∀ (α : Type) [Fintype α] (E : α → α → Prop), Valid E → Fixed E) ∧
    (¬ ∀ (α : Type) [Fintype α] (E : α → α → Prop), Valid E → Weak E) ∧
    (¬ ∀ (α : Type) [Fintype α] (E : α → α → Prop), Valid E → Strong E) := by
  obtain ⟨a,b,c,d⟩ := grid_failure 8 le_rfl
  exact ⟨fun h => a (h _ _ (valid 8)),fun h => b (h _ _ (valid 8)),
    fun h => c (h _ _ (valid 8)),fun h => d (h _ _ (valid 8))⟩

def ratios (t : ℕ) : Set ℝ :=
  {z | ∃ (α : Type) (i : Fintype α) (E : α → α → Prop), Valid E ∧
    z = ((@arbitrary α i E t : ℕ) : ℝ) / @stacked α i E t}

noncomputable def extremal (t : ℕ) : ℝ := sSup (ratios t)

theorem bounded_ratios (t : ℕ) (ht : 0 < t) : (t : ℝ) ∈ upperBounds (ratios t) := by
  rintro _ ⟨α,i,E,g,rfl⟩
  let _ : Fintype α := i
  have pos : (0 : ℝ) < stacked E t := by exact_mod_cast stack_positive g t ht
  apply (div_le_iff₀ pos).mpr
  exact_mod_cast ratio_bound g t ht

theorem extremal_lower : (18 : ℝ) / 17 ≤ extremal 2 := by
  refine GP.arbitrary_ratio.trans (liminf_le_of_le ?_ ?_)
  · refine ⟨0, eventually_map.mpr (Eventually.of_forall fun n => ?_)⟩
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro b h
    obtain ⟨n,hn⟩ := h.exists
    apply hn.trans
    apply le_csSup (s := ratios 2) ⟨_,bounded_ratios 2 (by decide)⟩
    refine ⟨GP.V n,inferInstance,GP.Adj,valid n,?_⟩
    rw [demands,stack_prices]

end GP.Game
#print axioms GP.Game.refutation
#print axioms GP.Game.extremal_lower
