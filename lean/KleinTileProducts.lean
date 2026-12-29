import KleinTileSynthesis

/-! Products of a circuit translate with the full vertical space
give orthogonal matrices. -/

namespace KleinTile

variable {V I Y : Type} [AddCommGroup V] [DecidableEq V] [Fintype I] [Fintype Y]
    {P : Geometry V I} {A : Stack P Y} {K : Circuit P}

theorem split_rows (A : Stack P Y) (D : Finset V) (y : Y) (u : V) (t : Y) (w : V) :
    (∑ p ∈ D ×ˢ (Finset.univ : Finset Y), A.entry p y u * A.entry p t w) =
    (∑ x ∈ D, P.eval x ((A.base y + u) + (A.base t + w))) *
    (∑ s, A.vert s y * A.vert s t) := by
  rw [Finset.sum_product,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [P.sumright]
  exact mul_mul_mul_comm _ _ _ _

theorem Standard.sum_rows (h : Standard K A) (a : V) (y : Y) (u : V)
    (hu : u ∈ P.block (A.layer y)) (t : Y) (w : V)
    (hw : w ∈ P.block (A.layer t)) (ne : y ≠ t ∨ u ≠ w) :
    (∑ p ∈ K.star a ×ˢ (Finset.univ : Finset Y), A.entry p y u * A.entry p t w) = 0 := by
  rw [split_rows]
  by_cases e : y = t
  · subst t
    have hz := P.inside (A.layer y) (Finset.mem_erase.mpr
      ⟨P.ne_zero_sum _ _ (ne.resolve_left (not_not.mpr rfl)),h.closed _ _ hu _ hw⟩)
    have c : (A.base y + u) + (A.base y + w) = u+w := by
      rw [add_add_add_comm,P.double,zero_add]
    simp only [c,h.translated_zero _ _ hz,zero_mul]
  · rw [h.across _ _ e,mul_zero]

theorem Standard.spectrum (h : Standard K A) (a : V) :
    Orthogonal A (K.star a ×ˢ (Finset.univ : Finset Y)) := by
  constructor
  · have e : (K.star a).card = 8 := (Finset.card_image_of_injective _
      (show Function.Injective (fun x : V => a+x) from fun _ _ f => add_left_cancel f)).trans K.eight
    rw [Finset.card_product,e,Finset.card_univ,A.eight]
  · exact h.sum_rows a
  · exact fun p hp q hq => h.sum_columns a p q
      (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hq).1


end KleinTile
