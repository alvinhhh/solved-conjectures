import HallDigits

/-! Two differences in the same layer are a unit multiple of one another. -/

namespace HallShift.Radix

variable {p n : ℕ} [NeZero p]

theorem factor (hp : p.Prime) {i : ℕ} (x : ZMod (p^n))
    (h : p^i ∣ x.val) (hn : ¬ p^(i+1) ∣ x.val) :
    ∃ u : (ZMod (p^n))ˣ, x = (u : ZMod (p^n)) * ↑(p^i : ℕ) := by
  obtain ⟨r,hr⟩ := h
  have nd : ¬ p ∣ r := by
    intro he
    apply hn
    rw [hr,pow_succ]
    exact Nat.mul_dvd_mul_left _ he
  have cop := (hp.coprime_iff_not_dvd.mpr nd).symm.pow_right n
  refine ⟨ZMod.unitOfCoprime r cop,?_⟩
  calc
    x = ↑x.val := (ZMod.natCast_zmod_val x).symm
    _ = _ := by rw [hr,Nat.cast_mul,ZMod.coe_unitOfCoprime,mul_comm]

theorem align (hp : p.Prime) (i : Fin n) (x y u v : ZMod (p^n))
    (h : Split (digits p n) i x y) (g : Split (digits p n) i u v) :
    ∃ k : ℕ, k.Coprime (Fintype.card (ZMod (p^n))) ∧ k • (x-y) = u-v := by
  obtain ⟨hx,hn⟩ := (layer i x y).mp h
  obtain ⟨hu,hm⟩ := (layer i u v).mp g
  obtain ⟨r,hr⟩ := factor hp _ hx hn
  obtain ⟨s,hs⟩ := factor hp _ hu hm
  let w := s * r⁻¹
  refine ⟨(w : ZMod (p^n)).val,?_,?_⟩
  · rw [ZMod.card]
    exact ZMod.val_coe_unit_coprime w
  · rw [nsmul_eq_mul,ZMod.natCast_zmod_val,hr,hs,← mul_assoc,
      ← Units.val_mul,show w * r = s from inv_mul_cancel_right _ _]

noncomputable def chart (hp : p.Prime) (n : ℕ) : Chart (ZMod (p^n)) n p where
  read := Equiv.ofBijective _ digits_bijective
  same := by
    intro i x y u v h eq
    apply (layer i u v).mpr
    rw [← eq]
    exact (layer i x y).mp h
  align := align hp

theorem active_iff {Q I : Type} (hp : p.Prime) (a : I → ZMod (p^n) × Q) (i : Fin n) :
    (chart hp n).active a i ↔
      ∃ x y, p^i.val ∣ ((a x).1 - (a y).1).val ∧
        ¬ p^(i.val+1) ∣ ((a x).1 - (a y).1).val := by
  change (∃ x y, Split (digits p n) i (a x).1 (a y).1) ↔ _
  simp only [layer]

end HallShift.Radix
