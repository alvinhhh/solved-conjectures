import PFrame
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Strictness from the Hermite data. Only the polynomial's existence and coefficient
signs are required as the first interpolation input. -/

noncomputable section

namespace PFrame

open MeasureTheory TopologicalSpace Polynomial

section PolynomialData

def basisPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => X - C 1
  | n + 2 => (X - C 2) * basisPoly (n + 1) - basisPoly n

theorem eval_basisPoly (k : ℕ) (x : ℝ) : (basisPoly k).eval x = W k x := by
  induction k using Nat.twoStepInduction with
  | zero => simp [basisPoly, W]
  | one => simp [basisPoly, W]
  | more k h₀ h₁ => rw [basisPoly, W]; simp only [eval_sub, eval_mul, eval_X, eval_C, h₀, h₁]

theorem monic_basisPoly (k : ℕ) : IsMonicOfDegree (basisPoly k) k := by
  induction k using Nat.twoStepInduction with
  | zero => rw [basisPoly, isMonicOfDegree_zero_iff]
  | one => rw [basisPoly]; exact isMonicOfDegree_X_sub_one _
  | more k h₀ h₁ =>
    have hp := (isMonicOfDegree_X_sub_one (2 : ℝ)).mul h₁
    rw [show 1 + (k + 1) = k + 2 by omega] at hp
    rw [basisPoly]
    exact hp.sub (by rw [h₀.natDegree_eq]; omega)

def hermitePoly (d : ℝ) (c : ℕ → ℝ) : Polynomial ℝ :=
  C d + ∑ k ∈ band, C (c k) * basisPoly k

theorem eval_hermitePoly (d : ℝ) (c : ℕ → ℝ) (x : ℝ) :
    (hermitePoly d c).eval x = series band d c x := by
  simp only [hermitePoly, series, eval_add, eval_C, eval_finsetSum, eval_mul, eval_basisPoly]

theorem band_le (k : ℕ) (hk : k ∈ band) : k ≤ 8 := by
  simp only [band, Finset.mem_insert, Finset.mem_singleton] at hk
  omega

theorem degree_hermitePoly (d : ℝ) (c : ℕ → ℝ) : (hermitePoly d c).natDegree ≤ 8 := by
  unfold hermitePoly
  refine natDegree_add_le_of_degree_le (by simp) (natDegree_sum_le_of_forall_le _ _ ?_)
  intro k hk
  exact (natDegree_C_mul_le _ _).trans ((monic_basisPoly k).natDegree_eq.le.trans (band_le k hk))

theorem leading_hermitePoly (d : ℝ) {c : ℕ → ℝ} (hc : ∀ k ∈ band, 0 ≤ c k) :
    0 ≤ (hermitePoly d c).coeff 8 := by
  rw [hermitePoly, coeff_add, coeff_C_of_ne_zero (by decide : 8 ≠ 0), zero_add, finsetSum_coeff]
  refine Finset.sum_nonneg fun k hk => ?_
  rw [coeff_C_mul]
  apply mul_nonneg (hc k hk)
  rcases (band_le k hk).eq_or_lt with rfl | hlt
  · rw [((isMonicOfDegree_iff _ _).mp (monic_basisPoly 8)).2]
    exact zero_le_one
  · exact ge_of_eq (coeff_eq_zero_of_natDegree_lt ((monic_basisPoly k).natDegree_eq.trans_lt hlt))

def errorPoly : Polynomial ℝ :=
  X * (X - C 4) * (X - C 1) ^ 2 * (X - C a) ^ 2 * (X - C b) ^ 2

theorem monic_errorPoly : IsMonicOfDegree errorPoly 8 :=
  ((((isMonicOfDegree_X ℝ).mul (isMonicOfDegree_X_sub_one 4)).mul
    ((isMonicOfDegree_X_sub_one 1).pow 2)).mul ((isMonicOfDegree_X_sub_one a).pow 2)).mul
    ((isMonicOfDegree_X_sub_one b).pow 2)

theorem eval_errorPoly (x : ℝ) : errorPoly.eval x = Q x := by
  simp only [errorPoly, eval_mul, eval_sub, eval_pow, eval_C, eval_X, Q, quadratic]
  ring

theorem errorPoly_node {x : ℝ} (hx : Node x) : errorPoly.eval x = 0 := by
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [errorPoly]

theorem errorPoly_double {x : ℝ} (hx : x = a ∨ x = 1 ∨ x = b) :
    errorPoly.derivative.eval x = 0 := by
  rcases hx with rfl | rfl | rfl <;>
    simp [errorPoly, derivative_mul, derivative_pow]

theorem eighth_nonneg {P : Polynomial ℝ} (hd : P.natDegree ≤ 8) (hc : 0 ≤ P.coeff 8) (x : ℝ) :
    0 ≤ (derivative^[8] P).eval x := by
  have h := natDegree_iterate_derivative P 8
  rw [Nat.sub_eq_zero_of_le hd] at h
  rw [eq_C_of_natDegree_le_zero h, eval_C, coeff_iterate_derivative, zero_add, nsmul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg _) hc

end PolynomialData

section Rolle

/-- Each consecutive gap supplies a new root distinct from the original roots. -/
theorem between_roots (s : Finset ℝ) (g : ℝ → ℝ)
    (h : ∀ x ∈ s, ∀ y ∈ s, x < y → ∃ u ∈ Set.Ioo x y, g u = 0)
    (hs : ∀ x ∈ s, x ∈ Set.Icc (0 : ℝ) 4) :
    ∃ t : Finset ℝ, s.card ≤ t.card + 1 ∧
      ∀ u ∈ t, u ∈ Set.Ioo (0 : ℝ) 4 ∧ g u = 0 ∧ u ∉ s := by
  classical
  have hw : ∀ p : ℝ × ℝ, ∃ u : ℝ, p.1 ∈ s → p.2 ∈ s → p.1 < p.2 →
      u ∈ Set.Ioo p.1 p.2 ∧ g u = 0 := by
    intro p
    by_cases hp : p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 < p.2
    · obtain ⟨u, hu⟩ := h p.1 hp.1 p.2 hp.2.1 hp.2.2
      exact ⟨u, fun _ _ _ => hu⟩
    · exact ⟨0, fun hx hy hxy => (hp ⟨hx, hy, hxy⟩).elim⟩
  let v := fun p => Classical.choose (hw p)
  let t := ((s ×ˢ s).image v).filter (fun u => u ∈ Set.Ioo (0 : ℝ) 4 ∧ g u = 0)
  refine ⟨t \ s, Finset.card_le_sdiff_of_interleaved ?_, ?_⟩
  · intro x hx y hy hxy _
    have hu : v (x, y) ∈ Set.Ioo x y ∧ g (v (x, y)) = 0 :=
      Classical.choose_spec (hw (x, y)) hx hy hxy
    refine ⟨v (x, y), Finset.mem_filter.mpr ⟨?_, ?_, hu.2⟩, hu.1⟩
    · exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
    · exact ⟨(hs x hx).1.trans_lt hu.1.1, hu.1.2.trans_le (hs y hy).2⟩
  · intro u hu
    obtain ⟨hut, hus⟩ := Finset.mem_sdiff.mp hu
    exact ⟨(Finset.mem_filter.mp hut).2.1, (Finset.mem_filter.mp hut).2.2, hus⟩

theorem repeated_rolle (F : ℕ → ℝ → ℝ)
    (hd : ∀ k x, x ∈ Set.Ioo (0 : ℝ) 4 → HasDerivAt (F k) (F (k + 1) x) x)
    (n k : ℕ) (s : Finset ℝ) (hcard : n + 1 ≤ s.card)
    (hs : ∀ x ∈ s, x ∈ Set.Ioo (0 : ℝ) 4 ∧ F k x = 0) :
    ∃ u ∈ Set.Ioo (0 : ℝ) 4, F (k + n) u = 0 := by
  induction n generalizing k s with
  | zero =>
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
    exact ⟨x, hs x hx⟩
  | succ n ih =>
    have h : ∀ x ∈ s, ∀ y ∈ s, x < y → ∃ u ∈ Set.Ioo x y, F (k + 1) u = 0 := by
      intro x hx y hy hxy
      have hd' : ∀ u ∈ Set.Icc x y, HasDerivAt (F k) (F (k + 1) u) u :=
        fun u hu => hd k u ⟨(hs x hx).1.1.trans_le hu.1, hu.2.trans_lt (hs y hy).1.2⟩
      exact exists_hasDerivAt_eq_zero hxy
        (fun u hu => (hd' u hu).continuousAt.continuousWithinAt)
        ((hs x hx).2.trans (hs y hy).2.symm)
        (fun u hu => hd' u (Set.Ioo_subset_Icc_self hu))
    obtain ⟨t, ht, hu⟩ := between_roots s (F (k + 1)) h
      (fun x hx => Set.Ioo_subset_Icc_self (hs x hx).1)
    rw [show k + (n + 1) = k + 1 + n by omega]
    exact ih (k + 1) t (by omega) fun x hx => ⟨(hu x hx).1, (hu x hx).2.1⟩

theorem hermite_rolle (F : ℕ → ℝ → ℝ) (hcont : Continuous (F 0))
    (hd : ∀ k x, x ∈ Set.Ioo (0 : ℝ) 4 → HasDerivAt (F k) (F (k + 1) x) x)
    (hnode : ∀ x, Node x → F 0 x = 0)
    (hint : ∀ x, x = a ∨ x = 1 ∨ x = b → F 1 x = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 4) (hn : ¬Node t) (hz : F 0 t = 0) :
    ∃ u ∈ Set.Ioo (0 : ℝ) 4, F 8 u = 0 := by
  classical
  obtain ⟨ha, ha', hb, hb'⟩ := node_order
  let d : Finset ℝ := {a, 1, b}
  let s : Finset ℝ := insert t (insert 0 (insert 4 d))
  have hdmem : ∀ x, x ∈ d ↔ x = a ∨ x = 1 ∨ x = b := by
    intro x
    simp only [d, Finset.mem_insert, Finset.mem_singleton]
  have hdcard : d.card = 3 := by
    unfold d
    rw [Finset.card_insert_of_notMem (by simp [ha'.ne, (ha'.trans hb).ne]),
      Finset.card_insert_of_notMem (by simp [hb.ne]), Finset.card_singleton]
  have hts : t ∉ insert 0 (insert 4 d) := by
    simp only [Finset.mem_insert, hdmem]
    rintro (rfl | rfl | rfl | rfl | rfl) <;> exact hn (by simp [Node])
  have h₀ : (0 : ℝ) ∉ insert 4 d := by
    simp only [Finset.mem_insert, hdmem, not_or]
    exact ⟨by norm_num, ha.ne, by norm_num, by linarith⟩
  have h₄ : (4 : ℝ) ∉ d := by
    rw [hdmem]
    simp only [not_or]
    exact ⟨by linarith, by norm_num, hb'.ne'⟩
  have hc : s.card = 6 := by
    unfold s
    rw [Finset.card_insert_of_notMem hts, Finset.card_insert_of_notMem h₀,
      Finset.card_insert_of_notMem h₄, hdcard]
  have hdi : ∀ x ∈ d, x ∈ Set.Ioo (0 : ℝ) 4 := by
    intro x hx
    rcases (hdmem x).mp hx with rfl | rfl | rfl <;> constructor <;> linarith
  have hs : ∀ x ∈ s, x ∈ Set.Icc (0 : ℝ) 4 ∧ F 0 x = 0 := by
    intro x hx
    simp only [s, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact ⟨ht, hz⟩
    · exact ⟨by norm_num, hnode _ (by simp [Node])⟩
    · exact ⟨by norm_num, hnode _ (by simp [Node])⟩
    · refine ⟨Set.Ioo_subset_Icc_self (hdi x hx), hnode _ ?_⟩
      rcases (hdmem x).mp hx with rfl | rfl | rfl <;> simp [Node]
  have h : ∀ x ∈ s, ∀ y ∈ s, x < y → ∃ u ∈ Set.Ioo x y, F 1 u = 0 := by
    intro x hx y hy hxy
    exact exists_hasDerivAt_eq_zero hxy hcont.continuousOn
      ((hs x hx).2.trans (hs y hy).2.symm)
      (fun u hu => hd 0 u ⟨(hs x hx).1.1.trans_lt hu.1, hu.2.trans_le (hs y hy).1.2⟩)
  obtain ⟨u, hu, hnew⟩ := between_roots s (F 1) h (fun x hx => (hs x hx).1)
  have hdis : Disjoint u d := Finset.disjoint_left.mpr fun x hx hxd =>
    (hnew x hx).2.2 (by simp [s, hxd])
  refine repeated_rolle F hd 7 1 (u ∪ d) ?_ ?_
  · rw [Finset.card_union_of_disjoint hdis]
    omega
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact ⟨(hnew x hx).1, (hnew x hx).2.1⟩
    · exact ⟨hdi x hx, hint _ ((hdmem x).mp hx)⟩

end Rolle

section PowerGap

def falling (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => falling q k * (q - k)

theorem falling_eight_neg {q : ℝ} (hq : q ∈ Set.Ioo (4 : ℝ) 5) : falling q 8 < 0 := by
  have h₀ := hq.1
  have h₁ := hq.2
  have h : 0 < falling q 5 := by
    norm_num [falling]
    exact mul_pos (mul_pos (mul_pos (mul_pos (by linarith) (by linarith))
      (by linarith)) (by linarith)) (by linarith)
  have h₆ : falling q 6 < 0 := by
    rw [falling]
    exact mul_neg_of_pos_of_neg h (by norm_num; linarith)
  have h₇ : 0 < falling q 7 := by
    rw [falling]
    exact mul_pos_of_neg_of_neg h₆ (by norm_num; linarith)
  rw [falling]
  exact mul_neg_of_pos_of_neg h₇ (by norm_num; linarith)

def gapDeriv (q : ℝ) (P : Polynomial ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  falling q k * x ^ (q - k) - (derivative^[k] P).eval x

theorem gap_zero (q : ℝ) (P : Polynomial ℝ) (x : ℝ) :
    gapDeriv q P 0 x = x ^ q - P.eval x := by
  simp [gapDeriv, falling]

theorem gap_one (q : ℝ) (P : Polynomial ℝ) (x : ℝ) :
    gapDeriv q P 1 x = q * x ^ (q - 1) - P.derivative.eval x := by
  simp [gapDeriv, falling]

theorem gap_deriv (q : ℝ) (P : Polynomial ℝ) (k : ℕ) (x : ℝ)
    (hx : x ∈ Set.Ioo (0 : ℝ) 4) :
    HasDerivAt (gapDeriv q P k) (gapDeriv q P (k + 1) x) x := by
  have h := ((Real.hasDerivAt_rpow_const (x := x) (p := q - k)
    (Or.inl hx.1.ne')).const_mul (falling q k)).sub ((derivative^[k] P).hasDerivAt x)
  unfold gapDeriv
  rw [falling, Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one,
    show q - ((k : ℝ) + 1) = q - k - 1 by ring, mul_assoc]
  exact h

/-- The input in the first argument is just the Hermite interpolation
with nonnegative nonconstant coefficients, omitting index six. -/
def HermiteData (q : ℝ) : Prop :=
  ∃ (d : ℝ) (c : ℕ → ℝ), (∀ k ∈ band, 0 ≤ c k) ∧
    (∀ x, Node x → x ^ q = series band d c x) ∧
    ∀ x, x = a ∨ x = 1 ∨ x = b → (hermitePoly d c).derivative.eval x = q * x ^ (q - 1)

theorem no_extra_root {q : ℝ} (hq : q ∈ Set.Ioo (4 : ℝ) 5) {P : Polynomial ℝ}
    (hdeg : P.natDegree ≤ 8) (hc : 0 ≤ P.coeff 8)
    (hnode : ∀ x, Node x → x ^ q = P.eval x)
    (hint : ∀ x, x = a ∨ x = 1 ∨ x = b → P.derivative.eval x = q * x ^ (q - 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 4) (hn : ¬Node t) (he : t ^ q = P.eval t) :
    False := by
  have hcont : Continuous (gapDeriv q P 0) := by
    rw [show gapDeriv q P 0 = fun x => x ^ q - P.eval x from funext (gap_zero q P)]
    exact (Real.continuous_rpow_const (q := q) (by linarith [hq.1])).sub P.continuous
  have hnode' : ∀ x, Node x → gapDeriv q P 0 x = 0 := by
    intro x hx
    rw [gap_zero, hnode x hx, sub_self]
  have hint' : ∀ x, x = a ∨ x = 1 ∨ x = b → gapDeriv q P 1 x = 0 := by
    intro x hx
    rw [gap_one, hint x hx, sub_self]
  obtain ⟨u, hu, hz⟩ := hermite_rolle (gapDeriv q P) hcont (gap_deriv q P)
    hnode' hint' ht hn (by rw [gap_zero, he, sub_self])
  have hneg := mul_neg_of_neg_of_pos (falling_eight_neg hq)
    (Real.rpow_pos_of_pos hu.1 (q - (8 : ℕ)))
  exact ((sub_neg.mpr (hneg.trans_le (eighth_nonneg hdeg hc u))).ne hz)

theorem minorant_of_hermite {q : ℝ} (hq : q ∈ Set.Ioo (4 : ℝ) 5)
    (hh : HermiteData q) : Minorant (fun t => t ^ q) := by
  obtain ⟨d, c, hc, hm, hs⟩ := hh
  refine ⟨d, c, hc, hm, ?_⟩
  intro t ht hn
  by_contra! hbad
  let r := (t ^ q - series band d c t) / Q t
  have hr : 0 ≤ r := div_nonneg_of_nonpos (sub_nonpos.mpr hbad) (Q_neg ht hn).le
  have he : r * Q t = t ^ q - series band d c t := div_mul_cancel₀ _ (Q_neg ht hn).ne
  let P := hermitePoly d c + C r * errorPoly
  have hdeg : P.natDegree ≤ 8 :=
    natDegree_add_le_of_degree_le (degree_hermitePoly d c)
      ((natDegree_C_mul_le _ _).trans monic_errorPoly.natDegree_eq.le)
  have hcoeff : 0 ≤ P.coeff 8 := by
    unfold P
    rw [coeff_add, coeff_C_mul, ((isMonicOfDegree_iff _ _).mp monic_errorPoly).2, mul_one]
    exact add_nonneg (leading_hermitePoly d hc) hr
  refine no_extra_root hq hdeg hcoeff ?_ ?_ ht hn ?_
  · intro x hx
    simp only [P, eval_add, eval_mul, eval_hermitePoly, errorPoly_node hx, mul_zero, add_zero,
      hm x hx]
  · intro x hx
    simp only [P, derivative_add, derivative_C_mul, eval_add, eval_mul, errorPoly_double hx,
      mul_zero, add_zero, hs x hx]
  · unfold P
    rw [eval_add, eval_hermitePoly, eval_mul, eval_C, eval_errorPoly, he]
    ring

end PowerGap

section Lift

variable {L V : Type*}

/-- The embedding lists the two distinct representatives of every line. -/
def liftLines (s : Finset L) (e : L × Bool ↪ V) : Finset V :=
  (s ×ˢ (Finset.univ : Finset Bool)).map e

theorem lift_card {s : Finset L} (e : L × Bool ↪ V) (hs : s.card = 60) :
    (liftLines s e).card = 120 := by
  simp [liftLines, Finset.card_product, hs]

theorem lift_sum (s : Finset L) (e : L × Bool ↪ V) (g : V → ℝ) :
    (∑ v ∈ liftLines s e, g v) = ∑ x ∈ s, (g (e (x, true)) + g (e (x, false))) := by
  rw [liftLines, Finset.sum_map, Finset.sum_product]
  simp only [Fintype.sum_bool]

theorem lift_odd [Neg V] (s : Finset L) (e : L × Bool ↪ V)
    (he : ∀ x, e (x, false) = -e (x, true)) {g : V → ℝ}
    (hg : ∀ v, g (-v) = -g v) : (∑ v ∈ liftLines s e, g v) = 0 := by
  rw [lift_sum]
  exact Finset.sum_eq_zero fun x _ => by rw [he, hg, add_neg_cancel]

theorem lift_even [Neg V] [MeasurableSpace L] [TopologicalSpace L] [CompactSpace L]
    [OpensMeasurableSpace L] [MeasurableSingletonClass L] {μ : Measure L}
    [IsProbabilityMeasure μ] {s : Finset L} (hμ : μ = uniform s) (e : L × Bool ↪ V)
    (he : ∀ x, e (x, false) = -e (x, true)) {g : V → ℝ}
    (hg : ∀ v, g (-v) = g v) {z : L × L → ℝ} {k n : ℕ}
    {Y : Fin n → L → ℝ} (hy : ∀ i, Continuous (Y i))
    (hid : ∀ x y, (2 * (k : ℝ) + 1) * W k (z (x, y)) = ∑ i, Y i x * Y i y)
    (hz : energy μ z (W k) = 0) (i : Fin n) (hi : ∀ x, g (e (x, true)) = Y i x) :
    (∑ v ∈ liftLines s e, g v) = 0 := by
  have h := addition_means hy hid hz i
  rw [hμ, integral_uniform] at h
  have hsum := (mul_eq_zero_iff_left (show (1 / 60 : ℝ) ≠ 0 by norm_num)).mp h
  rw [lift_sum]
  simp only [he, hg, hi, Finset.sum_add_distrib, hsum, add_zero]

end Lift

/-- Equality with the reference value suffices. No design classification is used here. -/
theorem hermite_equality {L : Type*} [MeasurableSpace L] [TopologicalSpace L]
    [OpensMeasurableSpace L] [CompactSpace L] [SecondCountableTopology L]
    [MeasurableSingletonClass L] {μ ν : Measure L} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {z : L × L → ℝ} {p : ℝ}
    (hz : Continuous z) (hrange : ∀ r, z r ∈ Set.Icc (0 : ℝ) 4)
    (hdiag : ∀ x y, z (x, y) = 4 ↔ x = y)
    (hν : Reference ν z) (ha : ∀ k ∈ band, Addition z k)
    (hp : p ∈ Set.Ioo (8 : ℝ) 10) (hh : HermiteData (p / 2))
    (he : energy μ z (fun t => t ^ (p / 2)) ≤ energy ν z (fun t => t ^ (p / 2))) :
    Minimizes μ z (fun t => t ^ (p / 2)) ∧ Contact μ z ∧ Uniform60 μ ∧ Reference μ z ∧
      ∀ k ∈ insert 5 low, energy μ z (W k) = 0 ∧ ∀ x, row μ z (W k) x = 0 := by
  have hq : p / 2 ∈ Set.Ioo (4 : ℝ) 5 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hm := minorant_of_hermite hq hh
  have hmin := reference_minimizes hz hrange hν ha
    (Real.continuous_rpow_const (show 0 ≤ p / 2 by linarith [hp.1])) hm
  have hμ : Minimizes μ z (fun t => t ^ (p / 2)) := fun ρ hρ => he.trans (hmin ρ hρ)
  exact ⟨hμ, power_rigidity hz hrange hdiag hν ha hp hm hμ⟩

/-- The geometric input here is solely a classification of unweighted 60-point designs. -/
theorem hermite_minimizers {L : Type*} [MeasurableSpace L] [TopologicalSpace L]
    [OpensMeasurableSpace L] [CompactSpace L] [SecondCountableTopology L]
    [MeasurableSingletonClass L] {μ ν : Measure L} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {z : L × L → ℝ} {p : ℝ}
    (hz : Continuous z) (hrange : ∀ r, z r ∈ Set.Icc (0 : ℝ) 4)
    (hdiag : ∀ x y, z (x, y) = 4 ↔ x = y)
    (hν : Reference ν z) (ha : ∀ k ∈ band, Addition z k)
    (hp : p ∈ Set.Ioo (8 : ℝ) 10) (hh : HermiteData (p / 2))
    {G : Type*} (T : G → L ↪ L) (hmeas : ∀ g, Measurable (T g))
    (hpres : ∀ g x y, z (T g x, T g y) = z (x, y))
    (hclass : ∀ s t : Finset L, s.card = 60 → t.card = 60 → Design z s → Design z t →
      ∃ g, t = s.map (T g)) :
    Minimizes μ z (fun t => t ^ (p / 2)) ↔ ∃ g, μ = ν.map (T g) :=
  power_minimizers hz hrange hdiag hν ha hp
    (minorant_of_hermite ⟨by linarith [hp.1], by linarith [hp.2]⟩ hh) T hmeas hpres hclass

end PFrame

#print axioms PFrame.basisPoly
#print axioms PFrame.eval_basisPoly
#print axioms PFrame.monic_basisPoly
#print axioms PFrame.hermitePoly
#print axioms PFrame.eval_hermitePoly
#print axioms PFrame.band_le
#print axioms PFrame.degree_hermitePoly
#print axioms PFrame.leading_hermitePoly
#print axioms PFrame.errorPoly
#print axioms PFrame.monic_errorPoly
#print axioms PFrame.eval_errorPoly
#print axioms PFrame.errorPoly_node
#print axioms PFrame.errorPoly_double
#print axioms PFrame.eighth_nonneg
#print axioms PFrame.between_roots
#print axioms PFrame.repeated_rolle
#print axioms PFrame.hermite_rolle
#print axioms PFrame.falling
#print axioms PFrame.falling_eight_neg
#print axioms PFrame.gapDeriv
#print axioms PFrame.gap_zero
#print axioms PFrame.gap_one
#print axioms PFrame.gap_deriv
#print axioms PFrame.HermiteData
#print axioms PFrame.no_extra_root
#print axioms PFrame.minorant_of_hermite
#print axioms PFrame.liftLines
#print axioms PFrame.lift_card
#print axioms PFrame.lift_sum
#print axioms PFrame.lift_odd
#print axioms PFrame.lift_even
#print axioms PFrame.hermite_equality
#print axioms PFrame.hermite_minimizers
