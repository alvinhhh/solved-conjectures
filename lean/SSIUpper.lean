import SSIPath
import SSIShift
import SSIVariance
import SSICut
import SSIRecursion

noncomputable section
namespace SSI
open Finset Polynomial

variable {α : Type} [DecidableEq α] [Fintype α]

/-- Integrate a finite game along a shifted line with the tent weight. -/
def windowAvg (q : ℝ) (a : α → ℝ) (f : Game α) := cut q (path a f)

def bandMass (w : α → ℝ) (q : ℝ) (s : Bool) (a : α → ℝ) (A : Finset α) :=
  windowAvg q a (D A (V s w q))

theorem window_sub (q : ℝ) (a : α → ℝ) (f g : Game α) :
    windowAvg q a (f-g) = windowAvg q a f - windowAvg q a g := by
  simp only [windowAvg, path_sub, map_sub]

theorem window_smul (q : ℝ) (a : α → ℝ) (c : ℝ) (f : Game α) :
    windowAvg q a (c • f) = c * windowAvg q a f := by
  simp only [windowAvg, path_smul, map_smul, smul_eq_mul]

theorem band_add (w : α → ℝ) (q : ℝ) (s : Bool) (a : α → ℝ)
    (A B : Finset α) (hd : Disjoint A B) :
    bandMass w q s a (A ∪ B) = bandMass w q s a A + bandMass w q s a B := by
  unfold bandMass windowAvg D
  rw [sum_union hd, path_add, map_add]

private theorem path_positive (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (q : ℝ) (s : Bool)
    (a : α → ℝ) (A : Finset α) (p : ℝ) (hx : ∀ i, 0 ≤ p+a i ∧ p+a i ≤ 1) :
    0 ≤ (path a (D A (V s w q))).eval p := by
  rw [eval_path, avg]
  exact sum_nonneg fun S _ => mul_nonneg (mass_nonneg _ hx _ S) (swing_nonneg w hw q s A S)

omit [DecidableEq α] [Fintype α] in
private theorem valid_window (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1/2)
    (a : α → ℝ) (ha : ∀ i, |a i| ≤ q/64) (p : ℝ) (hp : p ∈ Set.Icc (q/2) (3*q/2))
    (i : α) : 0 ≤ p + a i ∧ p + a i ≤ 1 := by
  have h := window_open q p hq hq' hp (fun j => p+a j) (by
    intro j
    simpa only [add_sub_cancel_left] using ha j) i
  exact ⟨h.1.le, h.2.le⟩

private theorem v_bounds (w : α → ℝ) (q : ℝ) (s : Bool) (x : α → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : 0 ≤ avg x (V s w q) ∧ avg x (V s w q) ≤ 1 := by
  constructor
  · unfold avg
    refine sum_nonneg fun S _ => mul_nonneg (mass_nonneg _ hx _ S) ?_
    unfold V
    split <;> simp
  · rw [← avg_one x]
    refine avg_mono _ hx fun S => ?_
    unfold V
    split <;> simp

private theorem uncut_all_le (w : α → ℝ) (q : ℝ) (s : Bool)
    (hq : 0 < q) (hq' : q ≤ 1/2) (a : α → ℝ) (ha : ∀ i, |a i| ≤ q/64) :
    area (q/2) (3*q/2) (path a (D univ (V s w q))) ≤ 1 := by
  have hm : q/2 ≤ 3*q/2 := by linarith
  have hl := valid_window q hq hq' a ha (q/2) ⟨le_rfl, hm⟩
  have hr := valid_window q hq hq' a ha (3*q/2) ⟨hm, le_rfl⟩
  rw [← deriv_path, area_deriv, eval_path, eval_path]
  exact (sub_le_self _ (v_bounds w q s _ hl).1).trans (v_bounds w q s _ hr).2

private theorem path_shift_bound (q t : ℝ) (hq : 0 < q) (hq' : q ≤ 1/2)
    (ht : 0 < t) (ht' : t ≤ 1/256) (a : α → ℝ) (ha : ∀ i, |a i| ≤ q/64)
    (B : Finset α) (hB : q*t^2 * B.card ≤ 4)
    (f g : Game α) (hg : ∀ S, |f S| ≤ q*t^2 * g S)
    (p : ℝ) (hp : p ∈ Set.Icc (q/2) (3*q/2)) :
    |(path a (D B f)).eval p| ≤ ((9*t/2 : ℝ) •
      (path (bump a B (q*t/4)) g + path (bump a B (-(q*t/4))) g)).eval p := by
  rw [eval_smul, smul_eq_mul, eval_add, eval_path, eval_path, eval_path]
  have h := shifted q t p hq hq' ht ht' hp (fun i => p+a i)
    (fun i => by simpa only [add_sub_cancel_left] using ha i) B hB f g hg
  have hline (d : ℝ) : bump (fun i => p+a i) B d = (fun i => p + bump a B d i) := by
    funext i
    simp only [bump, add_assoc]
  rw [hline, hline] at h
  exact h

theorem band_nonneg (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (q : ℝ) (s : Bool)
    (hq : 0 < q) (hq' : q ≤ 1/2) (a : α → ℝ) (ha : ∀ i, |a i| ≤ q/64)
    (A : Finset α) : 0 ≤ bandMass w q s a A :=
  cut_nonneg hq _ fun p hp =>
    path_positive w hw q s a A p (valid_window q hq hq' a ha p hp)

theorem band_total_le (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (q : ℝ) (s : Bool)
    (hq : 0 < q) (hq' : q ≤ 1/2) (a : α → ℝ) (ha : ∀ i, |a i| ≤ q/64) :
    bandMass w q s a univ ≤ 1 :=
  (cut_le_area hq _ fun p hp =>
    path_positive w hw q s a univ p (valid_window q hq hq' a ha p hp)).trans
    (uncut_all_le w q s hq hq' a ha)

theorem band_omitted (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : W w univ = 1)
    (s : Bool) (q θ : ℝ) (hq : 0 < q) (hq' : q ≤ 1/2)
    (hδ : ∀ i, w i ≤ q * θ^2) :
    1 - bandMass w q s 0 univ ≤ 32 * θ^2 := by
  have h0 : ∀ i : α, |(0 : α → ℝ) i| ≤ q/64 := fun _ => by rw [Pi.zero_apply, abs_zero]; positivity
  have h := area_le_cut hq (path 0 (D univ (V s w q))) (fun p hp =>
    path_positive w hw q s 0 univ p (valid_window q hq hq' 0 h0 p hp))
  have ha : area (3*q/4) (5*q/4) (path 0 (D univ (V s w q))) =
      avg (fun _ => 5*q/4) (V s w q) - avg (fun _ => 3*q/4) (V s w q) := by
    rw [← deriv_path, area_deriv, eval_path, eval_path]
    simp only [Pi.zero_apply, add_zero]
  unfold bandMass windowAvg
  linarith only [h, ha, omitted w hw h1 s q θ hq hq' hδ]

private theorem abs_cut_le {q : ℝ} (hq : 0 < q) (F G : ℝ[X])
    (h : ∀ p ∈ Set.Icc (q/2) (3*q/2), |F.eval p| ≤ G.eval p) :
    |cut q F| ≤ cut q G := by
  have hl := cut_nonneg hq (G + F) (fun p hp => by
    rw [eval_add]
    linarith only [(abs_le.mp (h p hp)).1])
  have hr := cut_nonneg hq (G - F) (fun p hp => by
    rw [eval_sub]
    exact sub_nonneg.mpr (abs_le.mp (h p hp)).2)
  rw [map_add] at hl
  rw [map_sub] at hr
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hr]⟩

theorem window_shift_bound (q t : ℝ) (hq : 0 < q) (hq' : q ≤ 1/2)
    (ht : 0 < t) (ht' : t ≤ 1/256) (a : α → ℝ) (ha : ∀ i, |a i| ≤ q/64)
    (B : Finset α) (hB : q*t^2 * B.card ≤ 4)
    (f g : Game α) (hg : ∀ S, |f S| ≤ q*t^2 * g S) (M : ℝ)
    (hplus : windowAvg q (bump a B (q*t/4)) g ≤ M)
    (hminus : windowAvg q (bump a B (-(q*t/4))) g ≤ M) :
    |windowAvg q a (D B f)| ≤ 9*t*M := by
  have h := abs_cut_le hq _ _ (path_shift_bound q t hq hq' ht ht' a ha B hB f g hg)
  rw [map_smul, smul_eq_mul, map_add] at h
  unfold windowAvg at hplus hminus ⊢
  have hm := mul_le_mul_of_nonneg_left (add_le_add hplus hminus) ht.le
  exact h.trans (by linarith only [hm])

omit [Fintype α] in
theorem swing_mono (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (q : ℝ) (s : Bool)
    {A T : Finset α} (h : A ⊆ T) (S : Finset α) :
    D A (V s w q) S ≤ D T (V s w q) S := by
  rw [D_apply, D_apply]
  exact sum_le_sum_of_subset_of_nonneg h fun i _ _ => (swing_bounds w hw q s i S).1

theorem window_full_bound (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (q t : ℝ) (s : Bool)
    (hq : 0 < q) (hq' : q ≤ 1/2) (a : α → ℝ) (ha : ∀ i, |a i| ≤ q/64)
    (A : Finset α) (hA : ∀ i ∈ A, w i ≤ q*t^2) :
    |windowAvg q a (D univ (R w q (V s w q) A))| ≤ 4*t^2 := by
  have hd : 0 ≤ q*t^2 := by positivity
  have h := abs_cut_deriv hq (path a (R w q (V s w q) A))
      ((q*t^2) • path a (D univ (V s w q))) (fun p hp => by
    have hx := valid_window q hq hq' a ha p hp
    rw [eval_smul, smul_eq_mul, eval_path, eval_path]
    unfold avg
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => ?_)
    have hm := mass_nonneg _ hx univ S
    rw [abs_mul, abs_of_nonneg hm, mul_left_comm (q*t^2)]
    exact mul_le_mul_of_nonneg_left ((residual_le w hw q s A _ hA S).trans
      (mul_le_mul_of_nonneg_left (swing_mono w hw q s (subset_univ A) S) hd)) hm)
  rw [deriv_path, map_smul, smul_eq_mul] at h
  refine h.trans ?_
  calc
    _ ≤ 4/q * (q*t^2 * 1) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (uncut_all_le w q s hq hq' a ha) hd) (by positivity)
    _ = 4*t^2 := by rw [mul_one, ← mul_assoc, div_mul_cancel₀ _ hq.ne']

theorem power_vector (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : W w univ = 1)
    (s : Bool) (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    (∀ i, 0 ≤ phi (V s w q) i) ∧ (∑ i, phi (V s w q) i) = 1 := by
  constructor
  · intro i
    rw [← area_phi]
    refine area_nonneg zero_le_one _ fun p hp => ?_
    rw [eval_path, avg]
    refine sum_nonneg fun S _ => mul_nonneg (mass_nonneg _ ?_ univ S)
      (swing_bounds w hw q s i S).1
    intro j
    simpa only [Pi.zero_apply, add_zero] using (show 0 ≤ p ∧ p ≤ 1 from hp)
  · simp only [← area_phi, ← map_sum, ← path_sum]
    change area 0 1 (path 0 (D univ (V s w q))) = 1
    rw [← deriv_path, area_deriv, eval_path, eval_path]
    simp only [Pi.zero_apply, add_zero, avg_univ, avg_zero]
    have h0 : W w ∅ = 0 := by simp [W]
    have hw1 : test s q 1 := by cases s <;> simp [test] <;> linarith
    have hw0 : ¬ test s q 0 := by cases s <;> simp [test] <;> linarith
    unfold V
    rw [h1, h0, ite_eq_left hw1, ite_eq_right hw0, sub_zero]

theorem band_le_power (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (q : ℝ) (s : Bool)
    (hq : 0 < q) (hq' : q ≤ 1/2) (A : Finset α) :
    bandMass w q s 0 A ≤ ∑ i ∈ A, phi (V s w q) i := by
  have hpos (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :=
    path_positive w hw q s 0 A p (fun _ => by
      simpa only [Pi.zero_apply, add_zero] using (show 0 ≤ p ∧ p ≤ 1 from hp))
  let P := path 0 (D A (V s w q))
  have hr : area 0 1 P = ∑ i ∈ A, phi (V s w q) i := by
    unfold P D
    rw [path_sum, map_sum]
    exact sum_congr rfl fun i _ => area_phi _ i
  rw [← hr]
  have ht : cut q P ≤ area (q/2) (3*q/2) P := cut_le_area hq P fun p hp =>
    hpos p ⟨by linarith only [hq, hp.1], by linarith only [hq', hp.2]⟩
  have hl := area_nonneg (show 0 ≤ q/2 by positivity) P (fun p hp =>
    hpos p ⟨hp.1, by linarith only [hp.2, hq']⟩)
  have hh := area_nonneg (show 3*q/2 ≤ 1 by linarith) P (fun p hp =>
    hpos p ⟨by linarith only [hq, hp.1], hp.2⟩)
  change cut q P ≤ _
  linarith only [ht, hl, hh, area_split 0 (q/2) 1 P, area_split (q/2) (3*q/2) 1 P]

omit [DecidableEq α] in
private theorem mass_bounds (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : W w univ = 1) (B : Finset α) : 0 ≤ W w B ∧ W w B ≤ 1 := by
  refine ⟨sum_nonneg fun i _ => hw i, ?_⟩
  rw [← h1]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ B) fun i _ _ => hw i

omit [DecidableEq α] in
private theorem bound_count (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : W w univ = 1) (d : ℝ) (B : Finset α) (h : ∀ i ∈ B, d ≤ 4 * w i) :
    d * B.card ≤ 4 := by
  have hc : (∑ _ ∈ B, d) ≤ ∑ i ∈ B, 4 * w i := sum_le_sum h
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at hc
  have hm := (mass_bounds w hw h1 B).2
  unfold W at hm
  linarith only [hc, hm]

omit [Fintype α] in
private theorem bump_cube (q t : ℝ) (hq : 0 < q) (ht : 0 < t)
    (a : α → ℝ) (ha : cube a (q*t/4)) (B : Finset α)
    (d : ℝ) (hd : |d| ≤ q*t/4) : cube (bump a B d) (q*t/2) := by
  intro i
  have hb : |if i ∈ B then d else 0| ≤ q*t/4 := by
    split
    · exact hd
    · rw [abs_zero]
      positivity
  unfold bump
  exact (abs_add_le _ _).trans (by linarith only [ha i, hb])

private theorem D_compl (T : Finset α) (f : Game α) :
    D T f = D univ f - D Tᶜ f := by
  apply eq_sub_of_add_eq
  exact sum_add_sum_compl T (fun i => diff i f)

theorem band_compare (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : W w univ = 1)
    (s : Bool) (q t M : ℝ) (hq : 0 < q) (hq' : q ≤ 1/2) (ht : 0 < t)
    (ht' : t ≤ 1/256)
    (hM : ∀ b, cube b (q*t/2) → bandMass w q s b (tail w q t) ≤ M)
    (a : α → ℝ) (ha : cube a (q*t/4)) (A : Finset α)
    (hA : A ⊆ tail w q t \ tail w q (t/2)) :
    |W w (tail w q t) * bandMass w q s a A - W w A * bandMass w q s a (tail w q t)| ≤
      18*t*M + 4*t^2 := by
  let T := tail w q t
  let v := V s w q
  have hAT : A ⊆ T := fun i hi => (mem_sdiff.mp (hA hi)).1
  have hT (i : α) (hi : i ∈ T) : w i ≤ q*t^2 := (mem_filter.mp hi).2
  have hlow (i : α) (hi : i ∈ A) : q*t^2 ≤ 4*w i := by
    have h : ¬ w i ≤ q*(t/2)^2 :=
      fun h' => (mem_sdiff.mp (hA hi)).2 (mem_filter.mpr ⟨mem_univ i, h'⟩)
    linarith only [h]
  have hlarge (i : α) (hi : i ∈ Tᶜ) : q*t^2 ≤ 4*w i := by
    have h : ¬ w i ≤ q*t^2 :=
      fun h' => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ i, h'⟩)
    linarith only [h, hw i]
  have ha' : cube a (q/64) := fun i =>
    (ha i).trans (by linarith only [mul_le_mul_of_nonneg_left ht' hq.le, hq])
  have hshift (B U : Finset α) (hB : ∀ i ∈ B, q*t^2 ≤ 4 * w i) (hU : U ⊆ T) :
      |windowAvg q a (D B (R w q v U))| ≤ 9*t*M := by
    have hg (S : Finset α) : |R w q v U S| ≤ q*t^2 * D T v S :=
      (residual_le w hw q s U _ (fun i hi => hT i (hU hi)) S).trans
        (mul_le_mul_of_nonneg_left (swing_mono w hw q s hU S) (by positivity))
    exact window_shift_bound q t hq hq' ht ht' a ha' B (bound_count w hw h1 _ B hB)
      _ _ hg M (hM _ (bump_cube q t hq ht a ha B (q*t/4) (abs_of_pos (by positivity : 0 < q*t/4)).le))
      (hM _ (bump_cube q t hq ht a ha B (-(q*t/4)) (by rw [abs_neg]; exact (abs_of_pos (by positivity : 0 < q*t/4)).le)))
  have hleft := abs_le.mp (hshift A T hlow (fun _ h => h))
  have hright := abs_le.mp (hshift Tᶜ A hlarge hAT)
  have hfull := abs_le.mp (window_full_bound w hw q t s hq hq' a ha' A
    (fun i hi => hT i (hAT hi)))
  change |W w T * windowAvg q a (D A v) - W w A * windowAvg q a (D T v)| ≤ _
  rw [← window_smul, ← window_smul, ← window_sub, ← residual,
    D_compl T (R w q v A), window_sub, window_sub]
  unfold v at hleft hright ⊢
  exact abs_le.mpr ⟨by linarith only [hleft.1, hright.1, hfull.2],
    by linarith only [hleft.2, hright.2, hfull.1]⟩

theorem upper_small (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : W w univ = 1)
    (s : Bool) (q θ : ℝ) (hq : 0 < q) (hq' : q ≤ 1/2)
    (hθ : 0 < θ) (hθ' : θ ≤ 1/256) (hδ : ∀ i, w i ≤ q * θ^2) (E : Finset α) :
    |(∑ i ∈ E, phi (V s w q) i) - W w E| ≤ 256*θ := by
  have hcenter := recur_estimate w hw h1 q θ hq hθ hθ' hδ (bandMass w q s)
    (band_add w q s) (band_nonneg w hw q s hq hq') (band_total_le w hw q s hq hq')
    (fun t M ht ht' _ => band_compare w hw h1 s q t M hq hq' ht (ht'.trans hθ')) E
  have hmiss := band_omitted w hw h1 s q θ hq hq' hδ
  have hr : 1 - bandMass w q s 0 univ ≤ 16*θ := by
    linarith only [hmiss, hθ, mul_le_mul_of_nonneg_left hθ' hθ.le]
  have hcap := band_total_le w hw q s hq hq' 0
    (fun i => by rw [Pi.zero_apply, abs_zero]; positivity)
  have hpow := (power_vector w hw h1 s q hq (by linarith)).2
  have hsum := sum_add_sum_compl E (phi (V s w q))
  have hbands := band_add w q s 0 E Eᶜ disjoint_compl_right
  rw [union_compl] at hbands
  have hE := band_le_power w hw q s hq hq' E
  have hc := band_le_power w hw q s hq hq' Eᶜ
  obtain ⟨hw₀, hw₁⟩ := mass_bounds w hw h1 E
  obtain ⟨hl, hu⟩ := abs_le.mp hcenter
  apply abs_le.mpr
  constructor
  · linarith only [hl, hr, hE, mul_nonneg (sub_nonneg.mpr hw₁) (sub_nonneg.mpr hcap)]
  · linarith only [hu, hr, hsum, hbands, hpow, hc, mul_nonneg hw₀ (sub_nonneg.mpr hcap)]

end SSI

#print axioms SSI.window_sub
#print axioms SSI.window_smul
#print axioms SSI.band_add
#print axioms SSI.band_nonneg
#print axioms SSI.band_total_le
#print axioms SSI.band_omitted
#print axioms SSI.window_shift_bound
#print axioms SSI.swing_mono
#print axioms SSI.window_full_bound
#print axioms SSI.power_vector
#print axioms SSI.band_le_power
#print axioms SSI.band_compare
#print axioms SSI.upper_small
