import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.FieldTheory.Finite.Basic

/-! An additive map constant and nonzero on generators must be invariant under inversion. -/
namespace BinaryTrade

variable {F Q : Type} [Field F] [AddCommGroup Q]

private theorem polygon (f : F →+ Q) (v x : Fˣ) {p : ℕ} (hp : p.Prime)
    (hv : orderOf v = p) :
    ∑ i ∈ Finset.range p, f (↑(v ^ i * x) : F) = 0 := by
  have hv1 : (v : F) ≠ 1 := by
    intro e
    apply hp.ne_one
    rw [← hv,orderOf_eq_one_iff]
    exact Units.ext e
  have hvp : (v : F) ^ p = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hv, pow_orderOf_eq_one, Units.val_one]
  have s : ∑ i ∈ Finset.range p, (v : F) ^ i = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hv1)
    rw [geom_sum_mul, hvp, sub_self]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, ← map_sum, ← Finset.sum_mul, s,
    zero_mul, map_zero]

variable [Finite F] [CharP F 2]

private theorem no_square (f : F →+ Q) (z : Fˣ) (hz : orderOf z = Nat.card Fˣ)
    (ho : Odd (Nat.card Fˣ)) (hn : f z ≠ 0)
    (h : ∀ x : Fˣ, orderOf x = Nat.card Fˣ → f x = f z)
    {p : ℕ} (hp : p.Prime) (hd : p*p ∣ Nat.card Fˣ) : False := by
  have hdiv : p ∣ Nat.card Fˣ := (dvd_mul_right p p).trans hd
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' p hdiv
  have hi (i : ℕ) : f (↑(v^i*z) : F) = f z := by
    apply h
    refine Eq.trans ((Commute.all _ z).orderOf_mul_eq_right_of_forall_prime_mul_dvd
      (isOfFinOrder_of_finite _) ?_) hz
    intro l hl hlv
    have hi : orderOf (v^i) ∣ p := hv ▸ orderOf_pow_dvd (x := v) i
    have e := (Nat.prime_dvd_prime_iff_eq hl hp).mp (hlv.trans hi)
    rw [e,hz]
    exact (Nat.mul_dvd_mul_left p hi).trans hd
  have s := polygon f v z hp hv
  simp only [hi, Finset.sum_const, Finset.card_range] at s
  obtain ⟨k,hk⟩ := ho.of_dvd_nat hdiv
  have d : (2:ℕ) • f (z : F) = 0 := by
    rw [two_nsmul, ← map_add, CharTwo.add_self_eq_zero, map_zero]
  rw [hk, mul_comm 2, add_smul, mul_smul, d, smul_zero, zero_add, one_smul] at s
  exact hn s

omit [CharP F 2] in
private theorem grow (x : Fˣ) (hs : ∀ p : ℕ, p.Prime → ¬ p*p ∣ Nat.card Fˣ)
    (hx : orderOf x ≠ Nat.card Fˣ) :
    ∃ (p : ℕ) (v : Fˣ), p.Prime ∧ orderOf v = p ∧
      ∀ i ∈ Finset.range p, i ≠ 0 → orderOf x < orderOf (v^i*x) := by
  obtain ⟨d,hd⟩ := orderOf_dvd_natCard x
  have h1 : d ≠ 1 := by
    intro e
    rw [e, mul_one] at hd
    exact hx hd.symm
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h1
  let _ : Fact p.Prime := ⟨hp⟩
  have hpx : ¬ p ∣ orderOf x := fun e => hs p hp (hd ▸ Nat.mul_dvd_mul e hpd)
  obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' (G := Fˣ) p
    (hd ▸ hpd.trans (dvd_mul_left d (orderOf x)))
  refine ⟨p,v,hp,hv,?_⟩
  intro i hi hi0
  have hc : (orderOf v).Coprime i := by
    rw [hv]
    exact hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi0) (Finset.mem_range.mp hi))
  have he : (orderOf (v^i)).Coprime (orderOf x) := by
    rw [hc.orderOf_pow, hv]
    exact hp.coprime_iff_not_dvd.mpr hpx
  rw [(Commute.all _ x).orderOf_mul_eq_mul_orderOf_of_coprime he, hc.orderOf_pow, hv]
  exact lt_mul_of_one_lt_left (orderOf_pos x) hp.one_lt

theorem inversion (f : F →+ Q) (z : Fˣ) (hz : orderOf z = Nat.card Fˣ)
    (ho : Odd (Nat.card Fˣ)) (hn : f z ≠ 0)
    (h : ∀ x : Fˣ, orderOf x = Nat.card Fˣ → f x = f z) :
    ∀ a : F, f a = f a⁻¹ := by
  classical
  have hs : ∀ p : ℕ, p.Prime → ¬ p*p ∣ Nat.card Fˣ :=
    fun _ => no_square f z hz ho hn h
  have step (x : Fˣ) : f (x : F) = f (↑x⁻¹ : F) := by
    induction x using (measure (fun t : Fˣ => Nat.card Fˣ - orderOf t)).wf.induction with
    | h x ih =>
      by_cases hx : orderOf x = Nat.card Fˣ
      · exact (h x hx).trans (h x⁻¹ ((orderOf_inv x).trans hx)).symm
      obtain ⟨p,v,hp,hv,he⟩ := grow x hs hx
      have eq : ∑ i ∈ (Finset.range p).erase 0, f (↑(v^i*x) : F) =
          ∑ i ∈ (Finset.range p).erase 0, f (↑(v⁻¹^i*x⁻¹) : F) := by
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨hi0,hi⟩ := Finset.mem_erase.mp hi
        rw [inv_pow, ← mul_inv]
        apply ih
        change Nat.card Fˣ - orderOf (v^i*x) < Nat.card Fˣ - orderOf x
        have hl := he i hi hi0
        have hr := Nat.le_of_dvd (Nat.card_pos (α := Fˣ)) (orderOf_dvd_natCard (v^i*x))
        omega
      have a := (polygon f v x hp hv).trans (polygon f v⁻¹ x⁻¹ hp ((orderOf_inv _).trans hv)).symm
      have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase (Finset.range p)
        (fun i => f (↑(v⁻¹^i*x⁻¹) : F)) h0, eq] at a
      simpa only [pow_zero,one_mul] using add_right_cancel a
  intro a
  by_cases ha : a = 0
  · rw [ha,inv_zero]
  exact step (Units.mk0 a ha)

end BinaryTrade

#print axioms BinaryTrade.inversion
