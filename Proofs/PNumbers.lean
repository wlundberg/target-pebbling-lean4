import PGame

/-! The two maxima are defined literally as in (1.1). The minimum for a
target uses exact mass. Finiteness and attainment are proved before use. -/
namespace GP.Game
variable {α : Type} [Fintype α] {E : α → α → Prop}

noncomputable def price (E : α → α → Prop) (D : Config α) : ℕ :=
  sInf {m : ℕ | ∀ C, mass C = m → Meets E C D}

noncomputable def stacked (E : α → α → Prop) (t : ℕ) : ℕ :=
  sSup (Set.range fun v => price E (pileAt t v))

noncomputable def arbitrary (E : α → α → Prop) (t : ℕ) : ℕ :=
  sSup {p : ℕ | ∃ D, mass D = t ∧ price E D = p}

def support (D : Config α) : ℕ :=
  (Finset.univ.filter fun x => 0 < D x).card

theorem price_spec (g : Valid E) (D : Config α) (m : ℕ) :
    price E D ≤ m ↔ Enough E D m := by
  obtain ⟨p,hp⟩ := finite_supply g
  have hm := (exact_size E D _).mp (from_one p hp D)
  have suff : Enough E D (price E D) :=
    (exact_size E D _).mpr (Nat.sInf_mem
      (s := {k : ℕ | ∀ C, mass C = k → Meets E C D}) ⟨_,hm⟩)
  exact ⟨fun h C hC => suff C (h.trans hC), fun h =>
    Nat.sInf_le (s := {k : ℕ | ∀ C, mass C = k → Meets E C D}) ((exact_size E D _).mp h)⟩

private theorem bounded (g : Valid E) (t : ℕ) :
    BddAbove {p : ℕ | ∃ D, mass D = t ∧ price E D = p} := by
  obtain ⟨p,hp⟩ := finite_supply g
  refine ⟨p*t, ?_⟩
  rintro _ ⟨D,rfl,rfl⟩
  exact (price_spec g D _).mpr (from_one p hp D)

theorem stack_max (g : Valid E) (t : ℕ) :
    (∀ v, price E (pileAt t v) ≤ stacked E t) ∧
    ∃ v, price E (pileAt t v) = stacked E t := by
  have b : BddAbove (Set.range fun v => price E (pileAt t v)) := by
    refine (bounded g t).mono ?_
    rintro _ ⟨v,rfl⟩
    exact ⟨_,mass_pile t v,rfl⟩
  obtain ⟨v⟩ := g.1
  exact ⟨fun w => le_csSup b ⟨w,rfl⟩, Nat.sSup_mem (s := Set.range fun w => price E (pileAt t w)) ⟨_,v,rfl⟩ b⟩

theorem any_max (g : Valid E) (t : ℕ) :
    (∀ D, mass D = t → price E D ≤ arbitrary E t) ∧
    ∃ D, mass D = t ∧ price E D = arbitrary E t := by
  obtain ⟨v⟩ := g.1
  exact ⟨fun D h => le_csSup (bounded g t) ⟨D,h,rfl⟩,
    Nat.sSup_mem (s := {p : ℕ | ∃ D, mass D = t ∧ price E D = p}) ⟨_,_,mass_pile t v,rfl⟩ (bounded g t)⟩

theorem stack_le (g : Valid E) (t : ℕ) : stacked E t ≤ arbitrary E t := by
  obtain ⟨v,hv⟩ := (stack_max g t).2
  exact hv ▸ (any_max g t).1 _ (mass_pile t v)

/-- No sequence increases total mass, also when a target is already met. -/
theorem mass_bound {C D : Config α} (h : Meets E C D) : mass D ≤ mass C := by
  obtain ⟨Z,hZ,le⟩ := h
  have p : mass Z ≤ mass C := by
    clear le
    induction hZ with
    | refl => exact le_rfl
    | tail _ step ih =>
      obtain ⟨x,y,R,_,e,f⟩ := step
      simp only [e,mass_add,mass_unit] at ih
      rw [f,mass_add,mass_unit]
      omega
  exact le_trans (Finset.sum_le_sum (fun x _ => le x)) p

theorem stack_positive (g : Valid E) (t : ℕ) (ht : 0 < t) : 0 < stacked E t := by
  obtain ⟨v⟩ := g.1
  have h := (price_spec g _ _).mp ((stack_max g t).1 v)
  have b := mass_bound (h (pileAt (stacked E t) v) (mass_pile _ _).symm.le)
  rw [mass_pile,mass_pile] at b
  exact ht.trans_le b

theorem ratio_bound (g : Valid E) (t : ℕ) (ht : 0 < t) :
    arbitrary E t ≤ t * stacked E t := by
  have suff (v : α) : Enough E (unitAt v) (stacked E t) := by
    intro C hc
    obtain ⟨Z,hZ,h⟩ := (price_spec g _ _).mp ((stack_max g t).1 v) C hc
    refine ⟨Z,hZ,fun x => le_trans ?_ (h x)⟩
    change unitAt v x ≤ t * unitAt v x
    simpa only [one_mul] using Nat.mul_le_mul_right (unitAt v x) (show 1 ≤ t from ht)
  obtain ⟨D,hD,eq⟩ := (any_max g t).2
  rw [← eq, Nat.mul_comm]
  exact (price_spec g D _).mpr (by simpa only [hD] using from_one _ suff D)

def Equality (E : α → α → Prop) := ∀ t, 0 < t → arbitrary E t = stacked E t
def Fixed (E : α → α → Prop) :=
  ∀ D, 0 < mass D → ∃ v, price E D ≤ price E (pileAt (mass D) v)
def Weak (E : α → α → Prop) := ∀ D, 0 < mass D → price E D ≤ stacked E (mass D)
def Strong (E : α → α → Prop) :=
  ∀ D, 0 < mass D → price E D + support D ≤ stacked E (mass D) + 1

theorem equivalent (g : Valid E) :
    (Equality E ↔ Weak E) ∧ (Fixed E ↔ Weak E) ∧ (Strong E → Weak E) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro h D hD
    rw [← h _ hD]
    exact (any_max g _).1 D rfl
  · intro h t ht
    obtain ⟨D,hD,eq⟩ := (any_max g t).2
    refine le_antisymm ?_ (stack_le g t)
    rw [← eq, ← hD]
    exact h D (hD.symm ▸ ht)
  · intro h D hD
    obtain ⟨v,hv⟩ := h D hD
    exact hv.trans ((stack_max g _).1 v)
  · intro h D hD
    obtain ⟨v,hv⟩ := (stack_max g (mass D)).2
    exact ⟨v, hv.symm ▸ h D hD⟩
  · intro h D hD
    have pos : 0 < support D := by
      apply Finset.card_pos.mpr
      by_contra hn
      have z : mass D = 0 := Finset.sum_eq_zero fun x hx =>
        Nat.eq_zero_of_not_pos fun p => hn ⟨x,Finset.mem_filter.mpr ⟨hx,p⟩⟩
      omega
    have := h D hD
    omega

end GP.Game
