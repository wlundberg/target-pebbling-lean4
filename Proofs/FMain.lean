import FBridge
import FDegree
import FLimit

/-! Results for the two twelve-source families. See also the supplementary
proof guide and the verification record for individual statements. -/
namespace FP

theorem verified :
    ((∑ x, TP.degree x) = 2*27925 ∧ Diameter 14 false 16 ∧ Radius 14 false 9) ∧
    (TP.pebblingNumber 2 ≤ 133811 ∧ 133811 < 136771 ∧
     136771 ≤ TP.targetNumber TP.demand ∧ TP.targetNumber TP.demand ≤ TP.arbitraryNumber 2) ∧
    (∀ n r, 13 ≤ n →
      pebblingNumber n r 2 < arbitraryNumber n r 2 ∧
      (∀ v : V n r, targetNumber (stack 2 v) < targetNumber (demand n r)) ∧
      pebblingNumber n r 2 < targetNumber (demand n r) ∧
      pebblingNumber n r 2 + 1 < targetNumber (demand n r) + supportSize (demand n r)) ∧
    (Fintype.card (V 13 true) = 518 ∧ Diameter 13 true 15 ∧
     pebblingNumber 13 true 2 ≤ 67087 ∧ 67087 < 68377 ∧
     68377 ≤ targetNumber (demand 13 true)) ∧
    (∀ n r, 15 ≤ n → pebblingNumber n r 2 + 2^(n-2) ≤ targetNumber (demand n r)) ∧
    (∀ r, (24 : ℝ) / 23 ≤ Filter.liminf (fun n =>
      (targetNumber (demand n r) : ℝ) / pebblingNumber n r 2) Filter.atTop) :=
  ⟨⟨TP.edge_count, diameter 14 false, radius⟩, original_bounds, four, small, exponential, limit_ratio⟩

end FP
#print axioms FP.verified
