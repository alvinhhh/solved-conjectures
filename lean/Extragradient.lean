import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Projected extragradient on a finite box. -/
noncomputable section
namespace BoxVI

variable {K : Type}

def box (u : K → ℝ) : Set (K → ℝ) := Set.Icc 0 u

def clip (u a : K → ℝ) (k : K) := max 0 (min (u k) (a k))

def predict (u : K → ℝ) (F : (K → ℝ) → K → ℝ) (η : ℝ) (z : K → ℝ) :=
  clip u (z - η • F z)

def update (u : K → ℝ) (F : (K → ℝ) → K → ℝ) (η : ℝ) (z : K → ℝ) :=
  clip u (z - η • F (predict u F η z))

variable [Fintype K]

def dot (a b : K → ℝ) := ∑ k, a k * b k

def sq (a : K → ℝ) := ∑ k, (a k) ^ 2

def Solves (u : K → ℝ) (F : (K → ℝ) → K → ℝ) (z : K → ℝ) : Prop :=
  z ∈ box u ∧ ∀ q ∈ box u, 0 ≤ dot (F z) (q - z)

def MonoOn (u : K → ℝ) (F : (K → ℝ) → K → ℝ) : Prop :=
  ∀ z ∈ box u, ∀ w ∈ box u, 0 ≤ dot (F z - F w) (z - w)

def Bound (u : K → ℝ) (F : (K → ℝ) → K → ℝ) (L : ℝ) : Prop :=
  ∀ z ∈ box u, ∀ w ∈ box u, sq (F z - F w) ≤ L * sq (z - w)

end BoxVI
end

/-! Elementary facts on clipping in a finite box. -/
noncomputable section
namespace BoxVI

variable {K : Type} {u a q z : K → ℝ} {F : (K → ℝ) → K → ℝ} {η : ℝ}

theorem clip_mem (hu : 0 ≤ u) (a : K → ℝ) : clip u a ∈ box u := by
  exact ⟨fun _ => le_max_left _ _, fun k => max_le (hu k) (min_le_left _ _)⟩

theorem continuous_clip (u : K → ℝ) : Continuous (clip u) := by
  exact continuous_pi fun k => continuous_const.max (continuous_const.min (continuous_apply k))

theorem continuous_predict (u : K → ℝ) (η : ℝ) (hc : Continuous F) :
    Continuous (predict u F η) := by
  have h : Continuous (fun z => z - η • F z) := by
    refine continuous_pi fun k => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact (continuous_apply k).sub (continuous_const.mul ((continuous_apply k).comp hc))
  exact (continuous_clip u).comp h

private theorem scalar_optimal {a q u : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ q) (hr : q ≤ u) :
    (a - max 0 (min u a)) * (q - max 0 (min u a)) ≤ 0 := by
  rcases le_total u a with h | h
  · rw [min_eq_left h, max_eq_right hu]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr hr)
  rw [min_eq_right h]
  rcases le_total a 0 with ha | ha
  · rw [max_eq_left ha, sub_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg ha hl
  rw [max_eq_right ha, sub_self, zero_mul]

variable [Fintype K]

theorem clip_optimal (hu : 0 ≤ u) (a : K → ℝ) (hq : q ∈ box u) :
    dot (a - clip u a) (q - clip u a) ≤ 0 :=
  Finset.sum_nonpos fun k _ => scalar_optimal (hu k) (hq.1 k) (hq.2 k)

theorem solves_of_fixed (hu : 0 ≤ u) (hη : 0 < η) (hf : predict u F η z = z) :
    Solves u F z := by
  change clip u (z - η • F z) = z at hf
  refine ⟨hf ▸ clip_mem hu (z - η • F z), ?_⟩
  intro q hq
  have h := clip_optimal hu (z - η • F z) hq
  rw [hf] at h
  have e : dot (z - η • F z - z) (q - z) = -η * dot (F z) (q - z) := by
    simp only [dot, Finset.mul_sum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e] at h
  by_contra! hneg
  exact (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hη) hneg).not_ge h

theorem continuous_sq (K : Type) [Fintype K] : Continuous (sq (K := K)) := by
  exact continuous_finsetSum _ fun k _ => (continuous_apply k).pow 2

theorem sq_nonneg (a : K → ℝ) : 0 ≤ sq a :=
  Finset.sum_nonneg fun i _ => _root_.sq_nonneg (a i)

theorem sq_eq_zero : sq a = 0 ↔ a = 0 := by
  constructor
  · intro h
    funext k
    have he := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun i => (a i)^2) (fun i _ => _root_.sq_nonneg _)).mp h k (Finset.mem_univ k)
    exact sq_eq_zero_iff.mp he
  · rintro rfl
    simp [sq]

theorem clip_bound (hu : 0 ≤ u) (a b : K → ℝ) : sq (clip u a - clip u b) ≤ sq (a - b) := by
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [Pi.sub_apply]
  have ha := scalar_optimal (a := a k) (hu k) ((clip_mem hu b).1 k) ((clip_mem hu b).2 k)
  have hb := scalar_optimal (a := b k) (hu k) ((clip_mem hu a).1 k) ((clip_mem hu a).2 k)
  change (a k - clip u a k) * (clip u b k - clip u a k) ≤ 0 at ha
  change (b k - clip u b k) * (clip u a k - clip u b k) ≤ 0 at hb
  nlinarith only [ha, hb, _root_.sq_nonneg (a k - b k - (clip u a k - clip u b k))]

end BoxVI
end

/-! Existence for continuous monotone Lipschitz fields on finite boxes.
A small positive multiple of the identity gives a strict contraction after
a sufficiently short projected step. We pass to a limit of fixed points. -/
noncomputable section
namespace BoxVI

open Filter Topology

variable {K : Type} {F : (K → ℝ) → K → ℝ} {u z w : K → ℝ} {L ε η : ℝ}

private def reg (F : (K → ℝ) → K → ℝ) (ε : ℝ) (z : K → ℝ) := F z + ε • z

private theorem continuous_reg (hc : Continuous F) (ε : ℝ) : Continuous (reg F ε) := by
  refine continuous_pi fun k => ?_
  simp only [reg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ((continuous_apply k).comp hc).add (continuous_const.mul (continuous_apply k))

variable [Fintype K]

private theorem reg_identity (F : (K → ℝ) → K → ℝ) (z w : K → ℝ) (ε η : ℝ) :
    sq ((z - η • reg F ε z) - (w - η • reg F ε w)) =
      (1 - η * ε)^2 * sq (z - w) - (2 * η * (1 - η * ε)) * dot (F z - F w) (z - w)
        + η^2 * sq (F z - F w) := by
  simp only [sq, dot, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [reg, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem strict_step (hu : 0 ≤ u) (hm : MonoOn u F) (hb : Bound u F L)
    (hL : 0 ≤ L) (he : 0 < ε) (hs : 0 < η) (ha : η * (ε^2 + L) < ε)
    (hz : z ∈ box u) (hw : w ∈ box u) (hne : z ≠ w) :
    sq (predict u (reg F ε) η z - predict u (reg F ε) η w) < sq (z - w) := by
  have hd := (sq_nonneg (z - w)).lt_of_ne (Ne.symm (mt sq_eq_zero.mp (sub_ne_zero.mpr hne)))
  have hsmall : 0 < 1 - η * ε := by
    apply sub_pos.mpr
    apply lt_of_mul_lt_mul_right _ he.le
    nlinarith only [ha, mul_nonneg hs.le hL]
  have hfac : (1 - η * ε)^2 + η^2 * L < 1 := by
    nlinarith only [mul_lt_mul_of_pos_left ha hs, mul_pos hs he]
  have hterm := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs.le) hsmall.le)
    (hm z hz w hw)
  calc
    _ ≤ sq ((z - η • reg F ε z) - (w - η • reg F ε w)) := clip_bound hu _ _
    _ ≤ ((1 - η * ε)^2 + η^2 * L) * sq (z - w) := by
      rw [reg_identity]
      have ht := mul_le_mul_of_nonneg_left (hb z hz w hw) (_root_.sq_nonneg η)
      linarith only [ht, hterm]
    _ < sq (z - w) := by simpa only [one_mul] using mul_lt_mul_of_pos_right hfac hd

private theorem regularized (hu : 0 ≤ u) (hc : Continuous F) (hm : MonoOn u F)
    (hb : Bound u F L) (hL : 0 ≤ L) (he : 0 < ε) :
    ∃ q, Solves u (reg F ε) q := by
  have ha := add_pos_of_pos_of_nonneg (pow_pos he 2) hL
  obtain ⟨s, hs, hlt⟩ := exists_between (div_pos he ha)
  let p := predict u (reg F ε) s
  have hp : Continuous p := continuous_predict u s (continuous_reg hc ε)
  have compact : IsCompact (box u) := isCompact_Icc
  have nonempty : (box u).Nonempty := ⟨0, le_rfl, hu⟩
  have cr : Continuous (fun z => sq (p z - z)) := (continuous_sq K).comp (hp.sub continuous_id)
  obtain ⟨x, hx, hmin⟩ := compact.exists_isMinOn nonempty cr.continuousOn
  have hpx : p x ∈ box u := clip_mem hu _
  refine ⟨x, solves_of_fixed hu hs ?_⟩
  by_contra hne
  exact (strict_step hu hm hb hL he hs ((lt_div_iff₀ ha).mp hlt) hpx hx hne).not_ge
    (hmin hpx)

/-- A continuous monotone field with a squared Lipschitz bound has a
variational inequality solution on every nonempty finite box. -/
theorem exists_solution (hu : 0 ≤ u) (hc : Continuous F) (hm : MonoOn u F)
    (hb : Bound u F L) (hL : 0 ≤ L) : ∃ q, Solves u F q := by
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  have te : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose z hz using fun n => regularized hu hc hm hb hL (he n)
  have compact : IsCompact (box u) := isCompact_Icc
  obtain ⟨x, hx, φ, hφ, ht⟩ := compact.tendsto_subseq (fun n => (hz n).1)
  refine ⟨x, hx, ?_⟩
  intro q hq
  have ta := te.comp hφ.tendsto_atTop
  have tf := (hc.tendsto x).comp ht
  have tr : Tendsto (fun n => reg F (e (φ n)) (z (φ n))) atTop (𝓝 (F x)) := by
    simpa only [Function.comp_def, zero_smul, add_zero, reg] using tf.add (ta.smul ht)
  have tg : Tendsto (fun n => dot (reg F (e (φ n)) (z (φ n))) (q - z (φ n))) atTop
      (𝓝 (dot (F x) (q - x))) := by
    exact tendsto_finsetSum _ fun k _ =>
      (tendsto_pi_nhds.mp tr k).mul (tendsto_const_nhds.sub (tendsto_pi_nhds.mp ht k))
  exact ge_of_tendsto tg (Eventually.of_forall fun n => (hz (φ n)).2 q hq)

end BoxVI
end

/-! The two projections give a decrease in squared distance to every solution.
Compactness supplies one cluster point, and the same decrease forces the full
orbit to converge to it. -/

noncomputable section
namespace BoxVI

open Filter Topology

variable {K : Type} [Fintype K]
variable {u z q : K → ℝ} {F : (K → ℝ) → K → ℝ} {L η : ℝ}

/-- Completing a square keeps the Lipschitz bound in squared form. -/
private lemma projection_identity (z w y q A G : K → ℝ) (η : ℝ) :
    sq (y - q) + sq (z - w) + 2 * η * dot G (w - q) =
      sq (z - q) + η ^ 2 * sq (A - G)
        + 2 * dot (z - η • G - y) (q - y)
        + 2 * dot (z - η • A - w) (y - w)
        - sq (y - w - η • (A - G)) := by
  simp only [sq, dot, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma gap_nonneg (hm : MonoOn u F) (hq : Solves u F q) (hz : z ∈ box u) :
    0 ≤ dot (F z) (z - q) := by
  have h := hm z hz q hq.1
  have hsub : dot (F z - F q) (z - q) = dot (F z) (z - q) - dot (F q) (z - q) := by
    simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hsub] at h
  exact (hq.2 z hz).trans (sub_nonneg.mp h)

private lemma tendsto_of_distance_sq {x : ℕ → K → ℝ}
    (h : Tendsto (fun n => sq (x n - q)) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 q) := by
  refine tendsto_pi_nhds.mpr fun k => Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.eventually (gt_mem_nhds (pow_pos hε 2))] with n hn
  rw [Real.dist_eq]
  apply abs_lt_of_sq_lt_sq _ hε.le
  have hle : (x n k - q k) ^ 2 ≤ sq (x n - q) :=
    Finset.single_le_sum (f := fun i => ((x n - q) i) ^ 2)
      (fun i _ => _root_.sq_nonneg _) (Finset.mem_univ k)
  exact hle.trans_lt hn

/-- One-step estimate for an arbitrary comparator. The bound L controls
squared differences of F, so its coefficient is η² L. -/
theorem update_estimate (hu : 0 ≤ u) (hz : z ∈ box u)
    (hb : Bound u F L) (hq : q ∈ box u) (η : ℝ) :
    sq (update u F η z - q) + (1 - η ^ 2 * L) * sq (z - predict u F η z)
      + 2 * η * dot (F (predict u F η z)) (predict u F η z - q) ≤ sq (z - q) := by
  let w := predict u F η z
  let y := update u F η z
  have hw : w ∈ box u := clip_mem hu _
  have hy : y ∈ box u := clip_mem hu _
  have hp : dot (z - η • F z - w) (y - w) ≤ 0 := clip_optimal hu _ hy
  have hr : dot (z - η • F w - y) (q - y) ≤ 0 := clip_optimal hu _ hq
  have hL := mul_le_mul_of_nonneg_left (hb z hz w hw) (_root_.sq_nonneg η)
  change sq (y - q) + (1 - η ^ 2 * L) * sq (z - w) + 2 * η * dot (F w) (w - q) ≤ _
  linarith only [projection_identity z w y q (F z) (F w) η, hp, hr, hL,
    sq_nonneg (y - w - η • (F z - F w))]

theorem update_decrease (hu : 0 ≤ u) (hz : z ∈ box u)
    (hm : MonoOn u F) (hb : Bound u F L) (hη : 0 < η) (hq : Solves u F q) :
    sq (update u F η z - q) + (1 - η ^ 2 * L) * sq (z - predict u F η z) ≤ sq (z - q) := by
  have hw : predict u F η z ∈ box u := clip_mem hu _
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two hη.le)
    (gap_nonneg hm hq hw))).trans (update_estimate hu hz hb hq.1 η)

/-- The entire orbit converges to one solution, even if the variational
inequality has more than one solution. -/
theorem converges (hu : 0 ≤ u) (hz : z ∈ box u) (hc : Continuous F)
    (hm : MonoOn u F) (hb : Bound u F L) (hη : 0 < η) (hstep : η ^ 2 * L < 1)
    (hex : ∃ q, Solves u F q) :
    ∃ q, Solves u F q ∧ Tendsto (fun n : ℕ => (update u F η)^[n] z) atTop (𝓝 q) := by
  let x : ℕ → K → ℝ := fun n => (update u F η)^[n] z
  have hnext (n : ℕ) : x (n + 1) = update u F η (x n) :=
    Function.iterate_succ_apply' _ _ _
  have hx (n : ℕ) : x n ∈ box u := by
    cases n with
    | zero => exact hz
    | succ n => rw [hnext]; exact clip_mem hu _
  let c := 1 - η ^ 2 * L
  have hpos : 0 < c := sub_pos.mpr hstep
  have hdec (p : K → ℝ) (hp : Solves u F p) (n : ℕ) :
      sq (x (n + 1) - p) + c * sq (x n - predict u F η (x n)) ≤ sq (x n - p) := by
    rw [hnext]
    exact update_decrease hu (hx n) hm hb hη hp
  have hdist (p : K → ℝ) (hp : Solves u F p) :
      ∃ d, Tendsto (fun n => sq (x n - p)) atTop (𝓝 d) := by
    have hanti : Antitone (fun n => sq (x n - p)) :=
      antitone_nat_of_succ_le fun n =>
        (le_add_of_nonneg_right (mul_nonneg hpos.le (sq_nonneg _))).trans (hdec p hp n)
    refine ⟨_, tendsto_atTop_ciInf hanti ⟨0, ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    exact sq_nonneg _
  obtain ⟨q, _, φ, hφ, hq⟩ := (show IsCompact (box u) from isCompact_Icc).tendsto_subseq hx
  -- Consecutive distances have the same limit, so the residual vanishes at q.
  obtain ⟨p, hp⟩ := hex
  obtain ⟨d, hd⟩ := hdist p hp
  have hres : Tendsto (fun n => sq (x (φ n) - predict u F η (x (φ n)))) atTop
      (𝓝 (sq (q - predict u F η q))) :=
    ((continuous_sq K).tendsto _).comp (hq.sub (((continuous_predict u η hc).tendsto q).comp hq))
  have hlim : d + c * sq (q - predict u F η q) ≤ d :=
    le_of_tendsto_of_tendsto'
      ((hd.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)).add
        (tendsto_const_nhds.mul hres))
      (hd.comp hφ.tendsto_atTop) (fun n => hdec p hp (φ n))
  have hzero : sq (q - predict u F η q) = 0 := by
    refine le_antisymm ?_ (sq_nonneg _)
    by_contra! h
    exact (lt_add_of_pos_right d (mul_pos hpos h)).not_ge hlim
  have hsol := solves_of_fixed hu hη (sub_eq_zero.mp (sq_eq_zero.mp hzero)).symm
  -- Now measure distance to q itself. The subsequence forces its limit to be zero.
  refine ⟨q, hsol, tendsto_of_distance_sq ?_⟩
  obtain ⟨e, he⟩ := hdist q hsol
  have heq : e = sq (q - q) :=
    tendsto_nhds_unique (he.comp hφ.tendsto_atTop)
      (((continuous_sq K).tendsto _).comp (hq.sub tendsto_const_nhds))
  rw [heq, sq_eq_zero.mpr (sub_self q)] at he
  exact he

end BoxVI
end

#print axioms BoxVI.clip_mem
#print axioms BoxVI.continuous_clip
#print axioms BoxVI.continuous_predict
#print axioms BoxVI.clip_optimal
#print axioms BoxVI.solves_of_fixed
#print axioms BoxVI.continuous_sq
#print axioms BoxVI.sq_nonneg
#print axioms BoxVI.sq_eq_zero
#print axioms BoxVI.clip_bound
#print axioms BoxVI.exists_solution
#print axioms BoxVI.update_estimate
#print axioms BoxVI.update_decrease
#print axioms BoxVI.converges
