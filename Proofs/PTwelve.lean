import PNumbers

/-! Identify the generic game with the two twelve-source families. -/
namespace GP.Game.Twelve
variable {n : ℕ} {r : Bool}

theorem valid (n : ℕ) (r : Bool) : Valid (@FP.Adj n r) :=
  ⟨⟨FP.goal false⟩, fun _ _ h => h.ne, fun _ _ h => h.symm, FP.paths⟩

private theorem unit_eq (v : FP.V n r) : unitAt v = FP.token v := by
  funext x
  by_cases e : x = v <;> simp [unitAt,FP.token,e]

private theorem pile_eq (t : ℕ) (v : FP.V n r) : pileAt t v = FP.stack t v := by
  funext x
  unfold pileAt FP.stack
  rw [unit_eq]

theorem agrees (C D : FP.Board n r) : Meets FP.Adj C D ↔ FP.Solves C D := by
  have eq (Z : FP.Board n r) : Relation.ReflTransGen (Move FP.Adj) C Z ↔ FP.Steps C Z := by
    constructor
    · intro h
      induction h with
      | refl => exact .refl _
      | tail _ step ih =>
        obtain ⟨x,y,R,e,c,z⟩ := step
        rw [c,unit_eq] at ih
        rw [z,unit_eq]
        exact ih.trans (.step e (.refl _))
    · intro h
      induction h with
      | refl => exact .refl
      | @step R W x y e _ ih =>
        exact .head ⟨x,y,R,e,by rw [unit_eq],by rw [unit_eq]⟩ ih
  simp only [Meets, FP.Solves, eq]

theorem prices (D : FP.Board n r) : price FP.Adj D = FP.targetNumber D := by
  apply le_antisymm
  · apply (price_spec (valid n r) _ _).mpr
    exact fun C h => (agrees C D).mpr (FP.target_spec D C h)
  · apply FP.target_min
    exact fun C h => (agrees C D).mp ((price_spec (valid n r) D _).mp le_rfl C h)

theorem stack_prices (n : ℕ) (r : Bool) (t : ℕ) : stacked (@FP.Adj n r) t = FP.pebblingNumber n r t := by
  obtain ⟨a,v,eq⟩ := stack_max (valid n r) t
  obtain ⟨b,w,ew⟩ := FP.stack_maximum n r t
  rw [pile_eq,prices] at eq
  have hw := a w
  rw [pile_eq,prices,ew] at hw
  exact le_antisymm (eq ▸ b v) hw

theorem demands (n : ℕ) (r : Bool) (t : ℕ) : arbitrary (@FP.Adj n r) t = FP.arbitraryNumber n r t := by
  obtain ⟨a,D,hD,eq⟩ := any_max (valid n r) t
  obtain ⟨b,F,hF,ef⟩ := FP.arbitrary_maximum n r t
  rw [prices] at eq
  have hf := a F hF
  rw [prices,ef] at hf
  exact le_antisymm (eq ▸ b D hD) hf

/-- The extra digits in the packet estimates in the proof of Lemma 4.3. -/
theorem packet_counts (C : TP.Board) :
    (67200 ≤ TP.size C → 33143 ≤ TP.size (fun v => C v / 2)) ∧
    (134400 ≤ TP.size C → 32915 ≤ TP.size (fun v => C v / 4)) := by
  have a := TP.budget 2 (.inl rfl) C
  have b := TP.budget 4 (.inr rfl) C
  constructor <;> intro h <;> omega

/-- Attainment of the arbitrary maximum in the original notation of Section 5. -/
theorem original_maximum (t : ℕ) :
    (∀ D : TP.Board, TP.size D = t → TP.targetNumber D ≤ TP.arbitraryNumber t) ∧
    ∃ D : TP.Board, TP.size D = t ∧ TP.targetNumber D = TP.arbitraryNumber t := by
  obtain ⟨_,D,hD,eq⟩ := FP.arbitrary_maximum 14 false t
  rw [FP.same_target,FP.same_arbitrary] at eq
  exact ⟨fun F h => TP.target_min (TP.arbitrary_spec t F h),D,hD,eq⟩

end GP.Game.Twelve
