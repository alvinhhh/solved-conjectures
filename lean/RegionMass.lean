import RegionDefs

noncomputable section
open Classical Finset SketchLimit
namespace SketchRegion

variable {n : ℕ} {b : ℝ}

private theorem shift_bit (hb : 0 < b) (hb' : b < 1/2) (x h : Bit) :
    0 ≤ (if h ≠ 0 then odds b else 1) * bitMass b x ∧
    (if h ≠ 0 then odds b else 1) * bitMass b x ≤ bitMass b (x+h) := by
  have hp : 0 < 1 - b := by linarith
  have ht : 0 < odds b := div_pos hb hp
  have hmin (u : Bit) : b ≤ bitMass b u := by unfold bitMass; split <;> linarith
  have hmax : bitMass b x ≤ 1 - b := by unfold bitMass; split <;> linarith
  constructor
  · exact mul_nonneg (by split <;> positivity) (hb.le.trans (hmin x))
  by_cases hh : h = 0
  · simp [hh]
  rw [ite_eq_left hh]
  calc
    _ ≤ odds b * (1 - b) := mul_le_mul_of_nonneg_left hmax ht.le
    _ = b := div_mul_cancel₀ _ hp.ne'
    _ ≤ _ := hmin _

private theorem shift_mass (hb : 0 < b) (hb' : b < 1/2) (x h : Cube n) :
    odds b ^ wt h * mass b x ≤ mass b (x+h) := by
  have he : odds b ^ wt h = ∏ i, if h i ≠ 0 then odds b else 1 := by
    rw [← prod_filter, prod_const, wt]
  rw [he, mass, mass, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => (shift_bit hb hb' (x i) (h i)).1)
    (fun i _ => (shift_bit hb hb' (x i) (h i)).2)

-- On the support of w, translating by h can only swap the two bit factors.
private theorem shift_product (hb : 0 < b) (hb' : b < 1/2) (x h w : Cube n) :
    odds b ^ (2 * off h w) * (mass b x * mass b (x+w)) ≤
      mass b (x+h) * mass b (x+h+w) := by
  let r : Cube n := fun i => if w i = 0 then h i else 0
  have hr : wt r = off h w := by
    unfold wt off
    congr 1
    ext i
    by_cases hw : w i = 0 <;> simp [r, hw]
  have he : mass b (x+r) * mass b (x+w+r) = mass b (x+h) * mass b (x+h+w) := by
    unfold mass
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases hw : w i = 0
    · simp [r, hw]
    have casesBit : ∀ u v : Bit, v ≠ 0 → u = 0 ∨ u = v := by decide
    rcases casesBit (h i) (w i) hw with hh | hh
    · simp [r, hw, hh]
    · have hww : ∀ v : Bit, v + v = 0 := by decide
      simp [r, hw, hh, add_assoc, hww, mul_comm]
  have hm := mass_nonneg (p := b) ⟨hb.le, by linarith⟩ (n := n)
  have ht : 0 < odds b := div_pos hb (by linarith)
  rw [← he, ← hr, mul_comm 2, pow_mul, sq, mul_mul_mul_comm]
  exact mul_le_mul (shift_mass hb hb' x r) (shift_mass hb hb' (x+w) r)
    (mul_nonneg (by positivity) (hm _)) (hm _)

private theorem pair_estimate {P Q U V t z B : ℝ}
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (ht : 0 < t) (hpq : t * P ≤ Q) (hqp : t * Q ≤ P)
    (hz : z * (P * Q) ≤ U * V) (hb : B ^ 2 * (1+t) ^ 2 ≤ 4 * (z*t)) :
    B * (P+Q) ≤ U+V := by
  have hsum : t * (P+Q)^2 ≤ (1+t)^2 * (P*Q) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hqp)]
  apply le_of_sq_le_sq _ (add_nonneg hu hv)
  apply (mul_le_mul_iff_right₀ ht).mp
  calc
    _ = B^2 * (t * (P+Q)^2) := by ring
    _ ≤ B^2 * ((1+t)^2 * (P*Q)) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = B^2 * (1+t)^2 * (P*Q) := (mul_assoc _ _ _).symm
    _ ≤ 4 * (z*t) * (P*Q) := mul_le_mul_of_nonneg_right hb (mul_nonneg hp hq)
    _ = t * (4 * (z * (P*Q))) := by ring
    _ ≤ t * (4 * (U*V)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hz (by norm_num)) ht.le
    _ ≤ t * (U+V)^2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (U-V)]) ht.le

variable {V : Type} [AddCommGroup V] [Module Bit V]
    {A : Cube n →ₗ[Bit] V} {c : V}

private theorem shifted_out (b : ℝ) (A : Cube n →ₗ[Bit] V) (y : V) (h : Cube n) :
    (∑ x, if A x = y then mass b (x+h) else 0) = out b A (y + A h) := by
  unfold out
  rw [← Equiv.sum_comp (Equiv.addRight h) (fun x => if A x = y + A h then mass b x else 0)]
  simp only [Equiv.coe_addRight, map_add, add_right_cancel_iff]

private theorem sum_pair {B : ℝ} {h w : Cube n} (hh : A h = c) (hw : A w = 0)
    (hpair : ∀ x, B * (mass b x + mass b (x+w)) ≤ mass b (x+h) + mass b (x+h+w))
    (y : V) : B * out b A y ≤ out b A (y+c) := by
  have hsum : B * ((∑ x, if A x = y then mass b x else 0) +
      ∑ x, if A x = y then mass b (x+w) else 0) ≤
      (∑ x, if A x = y then mass b (x+h) else 0) +
      ∑ x, if A x = y then mass b (x+(h+w)) else 0 := by
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro x _
    by_cases hx : A x = y
    · simpa only [hx, ↓reduceIte, add_assoc] using hpair x
    · simp [hx]
  rw [shifted_out b A y w, shifted_out b A y h, shifted_out b A y (h+w),
    map_add, hh, hw, add_zero, add_zero] at hsum
  change B * (out b A y + out b A y) ≤ _ at hsum
  linarith only [hsum]

theorem mass_ratio {V : Type} [AddCommGroup V] [Module Bit V] {n k : ℕ}
    {A : Cube n →ₗ[Bit] V} {c : V} {a b : ℝ}
    (hg : Gate k a b) (hgood : Good k A c)
    (hs : ∀ d : ℕ, 2*d ≤ k → beta a b ≤ odds b ^ d)
    (hf : ∀ d s : ℕ, 3*d+1 ≤ k → d+s ≤ k+1 →
      (beta a b)^2 * (1+odds b^s)^2 ≤ 4*odds b^(2*d+s))
    (y : V) : beta a b * out b A y ≤ out b A (y+c) := by
  have hb := hg.1.trans hg.2.1
  have hb' := hg.2.2.1
  have hm := mass_nonneg (p := b) ⟨hb.le, by linarith⟩ (n := n)
  rcases hgood with ⟨h, hh, hd⟩ | ⟨h, w, hh, hw, hd, hds⟩
  · refine sum_pair hh (map_zero A) (fun x => ?_) y
    have hshort := (mul_le_mul_of_nonneg_right (hs _ hd) (hm x)).trans (shift_mass hb hb' x h)
    simpa only [add_zero, mul_add] using add_le_add hshort hshort
  · refine sum_pair hh hw (fun x => ?_) y
    have ht : 0 < odds b := div_pos hb (by linarith)
    have hww : w + w = 0 := by
      funext i
      exact (show ∀ v : Bit, v + v = 0 by decide) (w i)
    have hrev := shift_mass hb hb' (x+w) w
    rw [add_assoc, hww, add_zero] at hrev
    have hbound := hf _ _ hd hds
    rw [pow_add] at hbound
    exact pair_estimate (hm _) (hm _) (hm _) (hm _) (pow_pos ht _)
      (shift_mass hb hb' x w) hrev (shift_product hb hb' x h w) hbound

end SketchRegion
