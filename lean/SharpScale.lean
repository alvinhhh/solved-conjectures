import SharpSquare

/-! Multiplicative change in the complementary size under projection
that preserves the step set. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G]
variable {H K T : AddSubgroup G} {A B : Set G}

noncomputable def point (z : labels H A) : G := z.property.choose

theorem point_mem (z : labels H A) : point z ∈ A := z.property.choose_spec.1

theorem point_spec (z : labels H A) : red H (point z) = z.val := z.property.choose_spec.2

noncomputable def reduce_label (K : AddSubgroup G) (z : labels H A) : labels K A :=
  ⟨_,label K (point_mem z)⟩

theorem label_card (hk : H ≤ K) (inj : Thin H K A) :
    Nat.card (labels H A) = Nat.card (labels K A) := by
  apply Nat.card_eq_of_bijective (reduce_label K)
  constructor
  · intro x y h
    have he : red K (point x) = red K (point y) := congrArg Subtype.val h
    apply Subtype.ext
    rw [← point_spec x,← point_spec y]
    exact red_eq.mpr (inj _ (point_mem x) _ (point_mem y) (red_eq.mp he))
  · intro y
    let x : labels H A := ⟨_,label H (point_mem y)⟩
    have e : red H (point x) = red H (point y) := point_spec x
    exact ⟨x,Subtype.ext ((red_mono hk e).trans (point_spec y))⟩

theorem Cover.index [Finite G] (h : Cover H A B) :
    Nat.card (labels H A) * SharpSeries.size H A = H.index := by
  have e := Nat.card_eq_of_bijective _ h.bijective
  rw [Nat.card_prod] at e
  rw [← h.size]
  exact e

variable [Finite G]

theorem size_pos (h : Cover H A B) : 0 < size H A := by
  have hn : Nonempty (labels H B) := ⟨⟨_,label H h.zero⟩⟩
  rw [← h.size]
  exact Nat.card_pos

theorem size_mul (hk : H ≤ K) (inj : Thin H K A) (h : Cover K A B) :
    size H A = H.relIndex K * size K A := by
  obtain ⟨a,ha,_⟩ := h.covers 0
  have hn : Nonempty (labels H A) := ⟨⟨_,label H ha⟩⟩
  apply Nat.mul_left_cancel (show 0 < Nat.card (labels H A) from Nat.card_pos)
  rw [(h.restrict hk inj).index, label_card hk inj,
      Nat.mul_left_comm (Nat.card (labels K A)), h.index,
      AddSubgroup.relIndex_mul_index hk]

theorem square_scale (ht : H ≤ T) (hk : H ≤ K) (p : T ≤ phase H A)
    (inj : Thin H K A) (h : Cover K A B) :
    size T A = H.relIndex K * size (K ⊔ T) A := by
  obtain ⟨a,ha,_⟩ := h.covers 0
  have hi := square_inf ⟨a,ha⟩ ht hk p inj
  have hs := h.project le_sup_left (square_phase hk p)
  rw [size_mul le_sup_right (square_thin ht hk p inj) hs,square_index_symm hi]


end SharpSeries
