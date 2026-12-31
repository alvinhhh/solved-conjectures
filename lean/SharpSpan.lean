import SharpMerge

/-! A common period outside the subgroup spanned by the tile would be
destroyed by varying the complement in all the other cosets. -/

namespace SharpSeries

open scoped Classical

variable {G : Type} [AddCommGroup G] {H K D : AddSubgroup G}
variable {A B : Set G} {s : Series G} {t : Tail G}

theorem phase_le_of_subset (hz : (0 : G) ∈ A) (ad : A ⊆ D) (hd : H ≤ D) :
    phase H A ≤ D := by
  intro x hx
  have h := per_add (show x ∈ per (spread H A) from hx) (self_spread H A hz)
  rw [zero_add] at h
  obtain ⟨a,ha,e⟩ := h
  simpa only [sub_add_cancel] using D.add_mem (hd e) (ad ha)

noncomputable def slide (D : AddSubgroup G) (a x : G) : G := if x ∈ D then x else x+a

theorem slide_sub {x y a : G} (hy : y ∈ D) :
    slide D a (x-y) = slide D a x - y := by
  have e : x-y ∈ D ↔ x ∈ D := by
    refine ⟨fun h => ?_,fun h => D.sub_mem h hy⟩
    simpa only [sub_add_cancel] using D.add_mem h hy
  by_cases hx : x ∈ D
  · rw [slide,slide,ite_eq_left (e.mpr hx),ite_eq_left hx]
  · rw [slide,slide,ite_eq_right (mt e.mp hx),ite_eq_right hx]
    abel

theorem Cover.slide (h : Cover H A B) (ad : A ⊆ D) (hd : H ≤ D) (a : G) :
    Cover H A (SharpSeries.slide D a ⁻¹' B) := by
  refine ⟨?_,?_,?_,?_⟩
  · change SharpSeries.slide D a 0 ∈ B
    rw [SharpSeries.slide,ite_eq_left D.zero_mem]
    exact h.zero
  · apply le_per_iff.mpr
    intro x hx u hu
    change SharpSeries.slide D a (x + u) ∈ B
    rw [← sub_neg_eq_add,slide_sub (D.neg_mem (hd hu)),sub_neg_eq_add]
    exact per_add (h.stable hu) hx
  · intro x
    obtain ⟨b,hb,e⟩ := h.covers (SharpSeries.slide D a x)
    refine ⟨b,hb,?_⟩
    change SharpSeries.slide D a (x-b) ∈ B
    rwa [slide_sub (ad hb)]
  · intro x b hb c hc eb ec
    apply h.unique (SharpSeries.slide D a x) b hb c hc
    · rw [← slide_sub (ad hb)]
      exact eb
    · rw [← slide_sub (ad hc)]
      exact ec

theorem common_inside (hz : (0 : G) ∈ A) (ad : A ⊆ D) (hd : H ≤ D)
    (prod : common H A < phase (common H A) A) : common H A ≤ D := by
  have ne : (codes H A).Nonempty := by
    by_contra he
    exact prod.not_ge (by rw [common_top_of_empty he]; exact le_top)
  obtain ⟨B,hB⟩ := ne
  change Cover H A B at hB
  intro x hx
  by_contra out
  have b := per_add (hx B hB) hB.zero
  rw [zero_add] at b
  apply prod.not_ge
  apply phase_le_of_subset hz _ le_rfl
  intro a ha
  have h := hB.slide ad hd a
  have c := per_add (hx _ h) h.zero
  rw [zero_add] at c
  change slide D a x ∈ B at c
  rw [slide,ite_eq_right out] at c
  have mem := hB.unique (x+a) a ha 0 hz (by rwa [add_sub_cancel_right]) (by rwa [sub_zero])
  rw [sub_zero] at mem
  exact le_common H A mem

theorem Driven.inside (d : Driven A H t) (hz : (0 : G) ∈ A) (ad : A ⊆ D)
    (hd : H ≤ D) : D = ⊤ := by
  induction t generalizing H with
  | nil =>
    rw [Driven] at d
    exact top_unique (d ▸ hd)
  | cons a t ih =>
    obtain ⟨K,L⟩ := a
    rw [Driven] at d
    obtain ⟨_,kl,rfl,rfl,dt⟩ := d
    exact ih dt (phase_le_of_subset hz ad (common_inside hz ad hd kl))

theorem Greedy.spans (g : Greedy A s) (hz : (0 : G) ∈ A) : Spans A := by
  refine ⟨hz,fun D ad => g.2.inside hz ad ?_⟩
  rw [g.1]
  exact phase_le_of_subset hz ad bot_le

theorem sharp_spans [Finite G] (v : Allowed A s) (hz : (0 : G) ∈ A)
    (e : bound A s = count ⊥ A) : Spans A := (v.force ⟨0,hz⟩ e).spans hz


end SharpSeries
