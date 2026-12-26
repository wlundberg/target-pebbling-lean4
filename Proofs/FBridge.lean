import Final
import FResults

/-! Identification with the unmodified 914-vertex package. In particular,
the sharper bounds use exactly its adjacency relation and move semantics. -/
namespace FP

private theorem ident (l : L false) : full l = l := by
  rcases l with ⟨_,_⟩ | _
  · rfl
  · rfl

theorem same_edges (x y : V 14 false) : Adj x y ↔ TP.Adj x y := by
  constructor
  · intro h
    cases h with
    | bottom _ _ e => exact .bottom _ _ e
    | top _ _ e => exact .top _ _ e
    | side _ _ _ e => exact .side _ _ _ e
    | start s l e => exact .start s l (by simpa only [covers, ident] using e)
    | ret s l e => exact .ret s l (by simpa only [covers, ident] using e)
    | up _ _ _ e => exact .up _ _ _ e
    | down _ _ _ e => exact .down _ _ _ e
    | finish l b e => exact .finish l b (by simpa only [endsAt, ident] using e)
    | back l b e => exact .back l b (by simpa only [endsAt, ident] using e)
  · intro h
    cases h with
    | bottom _ _ e => exact .bottom _ _ e
    | top _ _ e => exact .top _ _ e
    | side _ _ _ e => exact .side _ _ _ e
    | start s l e => exact .start (r := false) s l (by unfold covers; rw [ident l]; exact e)
    | ret s l e => exact .ret (r := false) s l (by unfold covers; rw [ident l]; exact e)
    | up _ _ _ e => exact .up _ _ _ e
    | down _ _ _ e => exact .down _ _ _ e
    | finish l b e => exact .finish (r := false) l b (by unfold endsAt; rw [ident l]; exact e)
    | back l b e => exact .back (r := false) l b (by unfold endsAt; rw [ident l]; exact e)

theorem same_token (v : V 14 false) : token v = TP.token v := by
  funext x
  by_cases e : x = v <;> simp [token, TP.token, e]
  · rfl
  · exact e

theorem same_demand : demand 14 false = TP.demand := by
  unfold demand TP.demand
  rw [same_token, same_token]
  rfl

theorem same_steps (C Z : Board 14 false) : Steps C Z ↔ TP.Steps C Z := by
  constructor
  · intro h
    induction h with
    | refl _ => exact .refl _
    | @step R W x y e _ ih =>
      rw [same_token] at ih ⊢
      exact .step (R := R) ((same_edges x y).mp e) ih
  · intro h
    induction h with
    | refl _ => exact .refl _
    | @step R W x y e _ ih =>
      rw [← same_token y] at ih
      rw [← same_token x]
      exact .step (R := R) ((same_edges x y).mpr e) ih

theorem same_threshold (D : Board 14 false) (m : ℕ) :
    threshold D m ↔ TP.threshold D m := by
  unfold threshold TP.threshold Solves TP.Solves
  simp only [same_steps]
  rfl

theorem same_target (D : Board 14 false) : targetNumber D = TP.targetNumber D := by
  unfold targetNumber TP.targetNumber
  simp only [same_threshold]

theorem same_stack (t : ℕ) : pebblingNumber 14 false t = TP.pebblingNumber t := by
  unfold pebblingNumber TP.pebblingNumber
  simp only [same_threshold]
  congr 1
  apply Set.ext
  intro m
  have eq (z : V 14 false) : stack t z = TP.stack t z := by
    funext w
    unfold stack TP.stack
    rw [same_token]
  exact ⟨fun h z => (eq z) ▸ h z, fun h z => (eq z).symm ▸ h z⟩

theorem same_arbitrary (t : ℕ) : arbitraryNumber 14 false t = TP.arbitraryNumber t := by
  unfold arbitraryNumber TP.arbitraryNumber
  simp only [same_threshold]
  rfl

theorem original_bounds :
    TP.pebblingNumber 2 ≤ 133811 ∧ 133811 < 136771 ∧
    136771 ≤ TP.targetNumber TP.demand ∧ TP.targetNumber TP.demand ≤ TP.arbitraryNumber 2 := by
  have h := sharpened
  rw [same_stack, same_target, same_demand] at h
  exact ⟨h.1,h.2.1,h.2.2, TP.target_min (TP.arbitrary_spec 2 _ TP.size_demand)⟩

end FP
