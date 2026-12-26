import PNumbers

/-! Identify the generic game with the nine-source construction. -/
namespace GP.Game
variable {n : ℕ}

theorem valid (n : ℕ) : Valid (@GP.Adj n) :=
  ⟨⟨GP.goal false⟩, fun _ _ h => h.ne, fun _ _ h => h.symm, GP.paths⟩

private theorem unit_eq (v : GP.V n) : unitAt v = GP.token v := by
  funext x
  by_cases e : x = v <;> simp [unitAt,GP.token,e]

private theorem pile_eq (t : ℕ) (v : GP.V n) : pileAt t v = GP.stack t v := by
  funext x
  unfold pileAt GP.stack
  rw [unit_eq]

theorem agrees (C D : GP.Board n) : Meets GP.Adj C D ↔ GP.Solves C D := by
  have eq (Z : GP.Board n) : Relation.ReflTransGen (Move GP.Adj) C Z ↔ GP.Steps C Z := by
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
  simp only [Meets, GP.Solves, eq]

theorem prices (D : GP.Board n) : price GP.Adj D = GP.targetNumber D := by
  apply le_antisymm
  · apply (price_spec (valid n) _ _).mpr
    exact fun C h => (agrees C D).mpr (GP.target_spec D C h)
  · apply GP.target_min
    exact fun C h => (agrees C D).mp ((price_spec (valid n) D _).mp le_rfl C h)

theorem stack_prices (n t : ℕ) : stacked (@GP.Adj n) t = GP.pebblingNumber n t := by
  obtain ⟨a,v,eq⟩ := stack_max (valid n) t
  obtain ⟨b,w,ew⟩ := GP.stack_maximum n t
  rw [pile_eq,prices] at eq
  have hw := a w
  rw [pile_eq,prices,ew] at hw
  exact le_antisymm (eq ▸ b v) hw

theorem demands (n t : ℕ) : arbitrary (@GP.Adj n) t = GP.arbitraryNumber n t := by
  obtain ⟨a,D,hD,eq⟩ := any_max (valid n) t
  obtain ⟨b,F,hF,ef⟩ := GP.arbitrary_maximum n t
  rw [prices] at eq
  have hf := a F hF
  rw [prices,ef] at hf
  exact le_antisymm (eq ▸ b D hD) hf

end GP.Game
