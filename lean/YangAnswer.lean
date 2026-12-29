import YangUnique
import YangContact

open Set
noncomputable section
namespace YangSharp

/-- The root of (2.8). Only its values on Yang's interval are used. -/
def contactRatio (p : ℝ) : ℝ :=
  if hp : p ∈ Ioc 1 endpoint then (yang_root hp).choose else 0

theorem contactRatio_spec {p : ℝ} (hp : p ∈ Ioc 1 endpoint) :
    contactRatio p ∈ Ioo (0 : ℝ) 1 ∧ critical p (contactRatio p) = 0 ∧
    (∀ y ∈ Ioo (0 : ℝ) 1, critical p y = 0 → y = contactRatio p) ∧
    mean 1 (contactRatio p) / pm p 1 (contactRatio p) = sharp p := by
  rw [contactRatio, dite_eq_left hp]
  exact (yang_root hp).choose_spec

/-- The coefficient in Conjecture 1, defined by the root, not by a supremum. -/
def multiplier (p : ℝ) : ℝ := mean 1 (contactRatio p) / pm p 1 (contactRatio p)

theorem multiplier_eq {p : ℝ} (hp : p ∈ Ioc 1 endpoint) :
    multiplier p = beta p :=
  (contactRatio_spec hp).2.2.2.trans (sharp_eq hp.1.le)

theorem multiplier_least {p : ℝ} (hp : p ∈ Ioc 1 endpoint) :
    IsLeast {k : ℝ | ∀ a b : ℝ, 0 < a → 0 < b → a ≠ b → mean a b ≤ k * pm p a b}
      (multiplier p) := by
  rw [multiplier_eq hp]
  exact beta_isLeast hp.1.le

private theorem multiplier_pos {p : ℝ} (hp : p ∈ Ioc 1 endpoint) : 0 < multiplier p := by
  obtain ⟨hx, hy⟩ := (contactRatio_spec hp).1
  have ha := Real.arsinh_pos_iff.mpr (div_pos (sub_pos.mpr hy)
    (show 0 < 1 + contactRatio p by positivity))
  exact div_pos (div_pos (sub_pos.mpr hy) (mul_pos two_pos ha)) (pm_pos zero_lt_one hx)

private theorem ns_diff {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : DifferentiableAt ℝ ns x := by
  have h₁ : 0 < 1 + x := by linarith [hx.1]
  have ha := Real.arsinh_pos_iff.mpr (div_pos (sub_pos.mpr hx.2) h₁)
  have hu := ((hasDerivAt_id' x).const_sub 1).fun_div ((hasDerivAt_id' x).const_add 1) h₁.ne'
  exact (((hasDerivAt_id' x).const_sub 1).fun_div (hu.arsinh.const_mul 2)
    (mul_pos two_pos ha).ne').differentiableAt

private theorem touches {p : ℝ} (hp : p ∈ Ioc 1 endpoint) :
    YangContact.scaled (multiplier p) p (contactRatio p) = ns (contactRatio p) := by
  change multiplier p * power p (contactRatio p) = ns (contactRatio p)
  rw [← pm_unit, multiplier, div_mul_cancel₀ _ (pm_pos zero_lt_one (contactRatio_spec hp).1.1).ne']
  rfl

private theorem dominates {p : ℝ} (hp : p ∈ Ioc 1 endpoint) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ns t ≤ YangContact.scaled (multiplier p) p t := by
  rw [multiplier_eq hp]
  exact fun _ ht => ns_le_upper hp.1.le ht

def bound (p a b : ℝ) : ℝ := multiplier p * pm p a b

theorem bound_unit (p x : ℝ) :
    bound p 1 x = YangContact.scaled (multiplier p) p x := by
  rw [bound, pm_unit]
  rfl

/-- Every two orders in the proposed interval reverse order between their
points of contact. The normalized upper bounds cross only once. -/
theorem crossing {p q : ℝ} (hp : p ∈ Ioc 1 endpoint) (hq : q ∈ Ioc 1 endpoint)
    (hpq : p < q) :
    bound p 1 (contactRatio p) < bound q 1 (contactRatio p) ∧ bound q 1 (contactRatio q) < bound p 1 (contactRatio q) ∧
    contactRatio p < contactRatio q ∧ ∃ z ∈ Ioo (contactRatio p) (contactRatio q), bound p 1 z = bound q 1 z ∧
      ∀ w ∈ Ioo (0 : ℝ) 1, bound p 1 w = bound q 1 w → w = z := by
  have hx := (contactRatio_spec hp).1
  have hy := (contactRatio_spec hq).1
  simp only [bound_unit]
  exact YangContact.sharp_crossing (multiplier_pos hp) (multiplier_pos hq)
    (zero_lt_one.trans hp.1) hpq hx hy (ns_diff hx) (ns_diff hy)
    (dominates hp) (dominates hq) (touches hp) (touches hq)

/-- Yang's Conjecture 1 is false even with weak decrease. The positive
unequal arguments are fixed before the order varies. -/
theorem counterexample :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a ≠ b ∧
      ¬ AntitoneOn (fun p => multiplier p * pm p a b) (Ioc 1 endpoint) := by
  obtain ⟨p, hp, hpe⟩ := exists_between endpoint_bounds.1
  have h : p ∈ Ioc 1 endpoint := ⟨hp, hpe.le⟩
  have hq : endpoint ∈ Ioc 1 endpoint := ⟨endpoint_bounds.1, le_rfl⟩
  have hx := (contactRatio_spec h).1
  refine ⟨1, contactRatio p, zero_lt_one, hx.1, hx.2.ne', ?_⟩
  intro hd
  exact (crossing h hq hpe).1.not_ge (hd h hq hpe.le)

end YangSharp

#print axioms YangSharp.crossing
#print axioms YangSharp.counterexample
