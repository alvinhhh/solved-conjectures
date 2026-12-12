import SSIArea

namespace SSI
open Polynomial

private noncomputable def rise (q : ℝ) : ℝ[X] := C (4/q) * X - C 2
private noncomputable def fall (q : ℝ) : ℝ[X] := C 6 - C (4/q) * X

/-- Area weighted by the linear tent with plateau from 3q/4 to 5q/4. -/
noncomputable def cut (q : ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  (area (q/2) (3*q/4)).comp (LinearMap.mulLeft ℝ (rise q)) +
  area (3*q/4) (5*q/4) +
  (area (5*q/4) (3*q/2)).comp (LinearMap.mulLeft ℝ (fall q))

private theorem cut_apply (q : ℝ) (F : ℝ[X]) :
    cut q F = area (q/2) (3*q/4) (rise q * F) + area (3*q/4) (5*q/4) F +
      area (5*q/4) (3*q/2) (fall q * F) := rfl

private theorem corners {q : ℝ} (hq : 0 < q) :
    q/2 ≤ 3*q/4 ∧ 3*q/4 ≤ 5*q/4 ∧ 5*q/4 ≤ 3*q/2 := by
  refine ⟨sub_nonneg.mp ?_, sub_nonneg.mp ?_, sub_nonneg.mp ?_⟩
  · rw [show 3*q/4 - q/2 = q/4 by ring]
    positivity
  · rw [show 5*q/4 - 3*q/4 = q/2 by ring]
    positivity
  · rw [show 3*q/2 - 5*q/4 = q/4 by ring]
    positivity

private theorem heights {q : ℝ} (hq : 0 < q) :
    (rise q).eval (q/2) = 0 ∧ (rise q).eval (3*q/4) = 1 ∧
    (fall q).eval (5*q/4) = 1 ∧ (fall q).eval (3*q/2) = 0 := by
  have scale (a b : ℝ) : 4/q * (a*q/b) = a*4/b := by
    rw [← mul_div_assoc, mul_left_comm, div_mul_cancel₀ _ hq.ne']
  simp only [rise, fall, eval_sub, eval_mul, eval_C, eval_X, scale,
    ← mul_div_assoc (4/q) q 2, div_mul_cancel₀ _ hq.ne']
  norm_num

private theorem area_mono {l r : ℝ} (hlr : l ≤ r) (F G : ℝ[X])
    (h : ∀ p ∈ Set.Icc l r, F.eval p ≤ G.eval p) :
    area l r F ≤ area l r G := by
  rw [← sub_nonneg, ← map_sub]
  apply area_nonneg hlr
  intro p hp
  rw [eval_sub, sub_nonneg]
  exact h p hp

private theorem ramp_bounds {l r : ℝ} (hlr : l ≤ r) (W F : ℝ[X])
    (hW : ∀ p ∈ Set.Icc l r, W.eval p ∈ Set.Icc (0 : ℝ) 1)
    (hF : ∀ p ∈ Set.Icc l r, 0 ≤ F.eval p) :
    0 ≤ area l r (W * F) ∧ area l r (W * F) ≤ area l r F := by
  constructor
  · apply area_nonneg hlr
    intro p hp
    rw [eval_mul]
    exact mul_nonneg (hW p hp).1 (hF p hp)
  · apply area_mono hlr
    intro p hp
    rw [eval_mul]
    exact mul_le_of_le_one_left (hF p hp) (hW p hp).2

private theorem cut_bounds {q : ℝ} (hq : 0 < q) (F : ℝ[X])
    (hF : ∀ p ∈ Set.Icc (q/2) (3*q/2), 0 ≤ F.eval p) :
    area (3*q/4) (5*q/4) F ≤ cut q F ∧ cut q F ≤ area (q/2) (3*q/2) F := by
  obtain ⟨hab, hbc, hcd⟩ := corners hq
  obtain ⟨ha, hb, hc, hd⟩ := heights hq
  have hs : 0 ≤ 4/q := by positivity
  have up : Monotone (fun p => (rise q).eval p) := by
    intro p t hpt
    simp only [rise, eval_sub, eval_mul, eval_C, eval_X]
    exact sub_le_sub (mul_le_mul_of_nonneg_left hpt hs) le_rfl
  have down : Antitone (fun p => (fall q).eval p) := by
    intro p t hpt
    simp only [fall, eval_sub, eval_mul, eval_C, eval_X]
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hpt hs)
  have left := ramp_bounds hab (rise q) F
    (fun _ hp => ⟨ha.ge.trans (up hp.1), (up hp.2).trans hb.le⟩)
    (fun p hp => hF p ⟨hp.1, hp.2.trans (hbc.trans hcd)⟩)
  have right := ramp_bounds hcd (fall q) F
    (fun _ hp => ⟨hd.ge.trans (down hp.2), (down hp.1).trans hc.le⟩)
    (fun p hp => hF p ⟨(hab.trans hbc).trans hp.1, hp.2⟩)
  rw [cut_apply, ← area_split (q/2) (5*q/4) (3*q/2) F,
    ← area_split (q/2) (3*q/4) (5*q/4) F]
  exact ⟨(le_add_of_nonneg_left left.1).trans (le_add_of_nonneg_right right.1),
    add_le_add (add_le_add left.2 le_rfl) right.2⟩

theorem cut_nonneg {q : ℝ} (hq : 0 < q) (F : ℝ[X])
    (hF : ∀ p ∈ Set.Icc (q/2) (3*q/2), 0 ≤ F.eval p) : 0 ≤ cut q F := by
  obtain ⟨hab, hbc, hcd⟩ := corners hq
  exact (area_nonneg hbc F (fun p hp => hF p ⟨hab.trans hp.1, hp.2.trans hcd⟩)).trans
    (cut_bounds hq F hF).1

theorem area_le_cut {q : ℝ} (hq : 0 < q) (F : ℝ[X])
    (hF : ∀ p ∈ Set.Icc (q/2) (3*q/2), 0 ≤ F.eval p) :
    area (3*q/4) (5*q/4) F ≤ cut q F :=
  (cut_bounds hq F hF).1

theorem cut_le_area {q : ℝ} (hq : 0 < q) (F : ℝ[X])
    (hF : ∀ p ∈ Set.Icc (q/2) (3*q/2), 0 ≤ F.eval p) :
    cut q F ≤ area (q/2) (3*q/2) F :=
  (cut_bounds hq F hF).2

private theorem ramp_deriv (l r s : ℝ) (W F : ℝ[X]) (hd : derivative W = C s) :
    area l r (W * derivative F) =
      (W.eval r * F.eval r - W.eval l * F.eval l) - s * area l r F := by
  have e := area_deriv l r (W * F)
  rw [derivative_mul, hd, ← smul_eq_C_mul, map_add, map_smul, smul_eq_mul,
    eval_mul, eval_mul] at e
  rw [← e]
  ring

private theorem cut_deriv {q : ℝ} (hq : 0 < q) (F : ℝ[X]) :
    cut q (derivative F) = (4/q) * (area (5*q/4) (3*q/2) F - area (q/2) (3*q/4) F) := by
  obtain ⟨ha, hb, hc, hd⟩ := heights hq
  have up : derivative (rise q) = C (4/q) := by
    rw [rise, map_sub, derivative_C_mul_X, derivative_C, sub_zero]
  have down : derivative (fall q) = C (-(4/q)) := by
    rw [fall, map_sub, derivative_C, derivative_C_mul_X, zero_sub, map_neg]
  rw [cut_apply, ramp_deriv _ _ _ _ F up, area_deriv, ramp_deriv _ _ _ _ F down,
    ha, hb, hc, hd]
  ring

private theorem abs_area_le {l r : ℝ} (hlr : l ≤ r) (F G : ℝ[X])
    (h : ∀ p ∈ Set.Icc l r, |F.eval p| ≤ G.eval p) :
    |area l r F| ≤ area l r G := by
  refine abs_le.mpr ⟨?_, area_mono hlr F G (fun p hp => (abs_le.mp (h p hp)).2)⟩
  rw [← map_neg]
  apply area_mono hlr
  intro p hp
  rw [eval_neg]
  exact (abs_le.mp (h p hp)).1

theorem abs_cut_deriv {q : ℝ} (hq : 0 < q) (F G : ℝ[X])
    (h : ∀ p ∈ Set.Icc (q/2) (3*q/2), |F.eval p| ≤ G.eval p) :
    |cut q (derivative F)| ≤ (4/q)*area (q/2) (3*q/2) G := by
  obtain ⟨hab, hbc, hcd⟩ := corners hq
  have left := abs_area_le hab F G (fun p hp => h p ⟨hp.1, hp.2.trans (hbc.trans hcd)⟩)
  have right := abs_area_le hcd F G (fun p hp => h p ⟨(hab.trans hbc).trans hp.1, hp.2⟩)
  have mid := area_nonneg hbc G (fun p hp =>
    (abs_nonneg _).trans (h p ⟨hab.trans hp.1, hp.2.trans hcd⟩))
  have hs : 0 ≤ 4/q := by positivity
  rw [cut_deriv hq, abs_mul, abs_of_nonneg hs]
  apply mul_le_mul_of_nonneg_left _ hs
  rw [sub_eq_add_neg, ← area_split (q/2) (5*q/4) (3*q/2) G,
    ← area_split (q/2) (3*q/4) (5*q/4) G]
  refine (abs_add_le ..).trans ?_
  rw [abs_neg, add_comm |area (5*q/4) (3*q/2) F|]
  exact add_le_add (left.trans (le_add_of_nonneg_right mid)) right


end SSI

#print axioms SSI.cut_nonneg
#print axioms SSI.area_le_cut
#print axioms SSI.cut_le_area
#print axioms SSI.abs_cut_deriv
