import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The spending region, two weighted column totals and the convex lift.
Zero coefficients denote absent edges. On them spending and prices are fixed
at zero. All sums run over the original participants or projects. -/
noncomputable section
namespace CappedCES

variable {I J : Type}

def psi (t : ℝ) := t * Real.log t - t

def cone (a : I → J → ℝ) : Set (I → J → ℝ) :=
  {b | (∀ i j, 0 ≤ b i j) ∧ ∀ i j, a i j = 0 → b i j = 0}

def weights (s : I → ℝ) : Prop := ∀ i, 0 ≤ s i ∧ s i ≤ 1

variable [Fintype I] [Fintype J]

def row (b : I → J → ℝ) (i : I) := ∑ j, b i j
def total (b : I → J → ℝ) (j : J) := ∑ i, b i j

def feasible (a : I → J → ℝ) (B : I → ℝ) (R : J → ℝ) : Set (I → J → ℝ) :=
  {b | b ∈ cone a ∧ (∀ i, row b i ≤ B i) ∧ ∀ j, total b j ≤ R j}

def mixed (s : I → ℝ) (z b : I → J → ℝ) (j : J) :=
  ∑ i, (s i * z i j + (1 - s i) * b i j)

def comparison (s : I → ℝ) (c z b : I → J → ℝ) :=
  ∑ j, ((∑ i, (c i j * (z i j - b i j) - s i * (psi (z i j) - psi (b i j))))
    + psi (mixed s z b j) - psi (mixed s b z j))

def offset (s : I → ℝ) (b : I → J → ℝ) (j : J) := ∑ i, (1 - s i) * b i j

def balance (s : I → ℝ) (q : I → J → ℝ) (j : J) := 1 - ∑ i, s i * q i j

def rel (x y : ℝ) := x * Real.log (x / y)

def objective (s : I → ℝ) (c : I → J → ℝ) (B : I → ℝ) (R : J → ℝ)
    (b q : I → J → ℝ) (l : I → ℝ) (m : J → ℝ) :=
  (∑ i, B i * l i) + (∑ j, R j * m j) +
  ∑ j, ((∑ i, (s i * rel (b i j) (total b j) - c i j * b i j))
    + rel (offset s b j) (balance s q j))

/-- Domain of the finite convex program. Positive-weight logarithms and
relative entropy denominators are constrained to their natural domains. -/
structure Allowed (s : I → ℝ) (a c : I → J → ℝ) (B : I → ℝ) (R : J → ℝ)
    (b q : I → J → ℝ) (l : I → ℝ) (m : J → ℝ) : Prop where
  mem : b ∈ feasible a B R
  q_mem : q ∈ cone a
  row_nonneg : ∀ i, 0 ≤ l i
  col_nonneg : ∀ j, 0 ≤ m j
  remainder : ∀ j, 0 ≤ balance s q j
  denominator : ∀ j, 0 < offset s b j → 0 < balance s q j
  q_pos : ∀ i j, a i j ≠ 0 → 0 < s i → 0 < q i j
  x_pos : ∀ i j, a i j ≠ 0 → s i < 1 → 0 < total b j
  log_le : ∀ i j, a i j ≠ 0 →
    c i j ≤ l i + m j + s i * Real.log (q i j) + (1 - s i) * Real.log (total b j)

def Minimizes (s : I → ℝ) (a c : I → J → ℝ) (B : I → ℝ) (R : J → ℝ)
    (b q : I → J → ℝ) (l : I → ℝ) (m : J → ℝ) : Prop :=
  Allowed s a c B R b q l m ∧
  ∀ b' q' l' m', Allowed s a c B R b' q' l' m' →
    objective s c B R b q l m ≤ objective s c B R b' q' l' m'

/-- The price and complementary-slackness identities used in demand recovery. -/
structure Certificate (s : I → ℝ) (a c : I → J → ℝ) (B : I → ℝ) (R : J → ℝ)
    (b p : I → J → ℝ) (l : I → ℝ) (m : J → ℝ) : Prop where
  mem : b ∈ feasible a B R
  p_mem : p ∈ cone a
  row_nonneg : ∀ i, 0 ≤ l i
  col_nonneg : ∀ j, 0 ≤ m j
  row_eq : ∀ i, l i * (B i - row b i) = 0
  col_eq : ∀ j, m j * (R j - total b j) = 0
  paid : ∀ i j, p i j * total b j = b i j
  price_sum : ∀ j, (∑ i, p i j) ≤ 1
  p_pos : ∀ i j, a i j ≠ 0 → 0 < s i → 0 < p i j
  x_pos : ∀ i j, a i j ≠ 0 → s i < 1 → 0 < total b j
  log_le : ∀ i j, a i j ≠ 0 →
    c i j ≤ l i + m j + s i * Real.log (p i j) + (1 - s i) * Real.log (total b j)
  log_eq : ∀ i j, 0 < b i j →
    c i j = l i + m j + s i * Real.log (p i j) + (1 - s i) * Real.log (total b j)

def priceOf (b q : I → J → ℝ) (i : I) (j : J) :=
  if total b j = 0 then q i j else b i j / total b j

variable {a b : I → J → ℝ} {B : I → ℝ} {R : J → ℝ}

omit [Fintype J] in
theorem total_nonneg (h : b ∈ cone a) (j : J) : 0 ≤ total b j :=
  Finset.sum_nonneg (fun i _ => h.1 i j)

omit [Fintype J] in
theorem le_total (h : b ∈ cone a) (i : I) (j : J) : b i j ≤ total b j :=
  Finset.single_le_sum (f := fun k => b k j) (fun k _ => h.1 k j) (Finset.mem_univ i)

theorem cost_bound (h : b ∈ feasible a B R) : (∑ j, total b j) ≤ ∑ i, B i := by
  unfold total
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => h.2.1 i

omit [Fintype J] in
theorem mixed_self (s : I → ℝ) (b : I → J → ℝ) (j : J) :
    mixed s b b j = total b j := by
  exact Finset.sum_congr rfl fun i _ => by ring

theorem comparison_swap (s : I → ℝ) (c z b : I → J → ℝ) :
    comparison s c z b = -comparison s c b z := by
  unfold comparison
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (∑ i, (c i j * (z i j - b i j) - s i * (psi (z i j) - psi (b i j)))) =
      -∑ i, (c i j * (b i j - z i j) - s i * (psi (b i j) - psi (z i j))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  ring

theorem comparison_self (s : I → ℝ) (c b : I → J → ℝ) :
    comparison s c b b = 0 := by
  simp [comparison]

end CappedCES
end

/-! Convexity of the domain, including the finite relative entropy condition. -/
noncomputable section
namespace CappedCES

variable {I J : Type} {u v : ℝ}

private theorem cone_mix {a b b' : I → J → ℝ} (h : b ∈ cone a) (h' : b' ∈ cone a)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : u • b + v • b' ∈ cone a := by
  constructor
  · exact fun i j => add_nonneg (mul_nonneg hu (h.1 i j)) (mul_nonneg hv (h'.1 i j))
  · intro i j ha
    change u * b i j + v * b' i j = 0
    rw [h.2 i j ha, h'.2 i j ha, mul_zero, mul_zero, add_zero]

private theorem mix_le {x y z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hx : x ≤ z) (hy : y ≤ z) : u * x + v * y ≤ z := by
  refine (add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)).trans_eq ?_
  rw [← add_mul, huv, one_mul]

private theorem mix_pos {x y : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hx : 0 < x) (hy : 0 < y) : 0 < u * x + v * y := by
  rcases hu.eq_or_lt with h | h
  · rw [← h, zero_add] at huv
    rw [← h, huv, zero_mul, zero_add, one_mul]
    exact hy
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hv hy.le)

private theorem log_tangent {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    (Real.log x - Real.log z) * z ≤ x - z := by
  have h := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hx hz)) hz.le
  rw [Real.log_div hx.ne' hz.ne', sub_mul (x / z) 1 z, div_mul_cancel₀ _ hz.ne', one_mul] at h
  exact h

private theorem weighted_log_mix {w x y : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hw : 0 ≤ w) (hx : 0 < w → 0 < x) (hy : 0 < w → 0 < y) :
    w * (u * Real.log x + v * Real.log y) ≤ w * Real.log (u * x + v * y) := by
  rcases hw.eq_or_lt with h | h
  · simp [← h]
  · have hz := mix_pos hu hv huv (hx h) (hy h)
    apply mul_le_mul_of_nonneg_left _ hw
    apply le_of_mul_le_mul_right _ hz
    have h₁ := mul_le_mul_of_nonneg_left (log_tangent (hx h) hz) hu
    have h₂ := mul_le_mul_of_nonneg_left (log_tangent (hy h) hz) hv
    have h₃ := congrArg (fun t => t * (Real.log (u * x + v * y) * (u * x + v * y) -
      (u * x + v * y))) huv
    linarith only [h₁, h₂, h₃]

private theorem total_mix [Fintype I] (b b' : I → J → ℝ) (j : J) :
    total (u • b + v • b') j = u * total b j + v * total b' j := by
  simp only [total, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    Finset.mul_sum]

private theorem offset_mix [Fintype I] (s : I → ℝ) (b b' : I → J → ℝ) (j : J) :
    offset s (u • b + v • b') j = u * offset s b j + v * offset s b' j := by
  simp only [offset, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem balance_mix [Fintype I] (s : I → ℝ) (q q' : I → J → ℝ) (j : J)
    (huv : u + v = 1) :
    balance s (u • q + v • q') j = u * balance s q j + v * balance s q' j := by
  unfold balance
  rw [mul_sub, mul_sub, mul_one, mul_one, sub_add_sub_comm, huv, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    change s i * (u * q i j + v * q' i j) = _
    ring

-- A positive contribution to the offset needs both a positive mixing coefficient
-- and a positive offset. The same coefficient then preserves a positive balance.
private theorem scale_denominator {t x y : ℝ} (ht : 0 ≤ t) (h : 0 < x → 0 < y)
    (hp : 0 < t * x) : 0 < t * y := by
  have hx : 0 < x := lt_of_not_ge fun hn => hp.not_ge (mul_nonpos_of_nonneg_of_nonpos ht hn)
  have ht' : 0 < t := lt_of_not_ge fun hn => hp.not_ge (mul_nonpos_of_nonpos_of_nonneg hn hx.le)
  exact mul_pos ht' (h hx)

theorem Allowed.mix {I J : Type} [Fintype I] [Fintype J] {s : I → ℝ} {a c : I → J → ℝ}
    {B : I → ℝ} {R : J → ℝ} {b q b' q' : I → J → ℝ} {l l' : I → ℝ} {m m' : J → ℝ}
    (h : Allowed s a c B R b q l m) (h' : Allowed s a c B R b' q' l' m')
    (hs : weights s) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    Allowed s a c B R (u • b + v • b') (u • q + v • q') (u • l + v • l') (u • m + v • m') := by
  refine ⟨⟨cone_mix h.mem.1 h'.mem.1 hu hv, ?_, ?_⟩, cone_mix h.q_mem h'.q_mem hu hv,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa only [row, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      Finset.mul_sum] using mix_le hu hv huv (h.mem.2.1 i) (h'.mem.2.1 i)
  · intro j
    rw [total_mix]
    exact mix_le hu hv huv (h.mem.2.2 j) (h'.mem.2.2 j)
  · exact fun i => add_nonneg (mul_nonneg hu (h.row_nonneg i)) (mul_nonneg hv (h'.row_nonneg i))
  · exact fun j => add_nonneg (mul_nonneg hu (h.col_nonneg j)) (mul_nonneg hv (h'.col_nonneg j))
  · intro j
    rw [balance_mix s q q' j huv]
    exact add_nonneg (mul_nonneg hu (h.remainder j)) (mul_nonneg hv (h'.remainder j))
  · intro j
    rw [offset_mix, balance_mix s q q' j huv]
    intro hp
    by_cases hx : 0 < u * offset s b j
    · exact add_pos_of_pos_of_nonneg (scale_denominator hu (h.denominator j) hx)
        (mul_nonneg hv (h'.remainder j))
    · have hy : 0 < v * offset s b' j := by linarith only [hp, hx]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hu (h.remainder j))
        (scale_denominator hv (h'.denominator j) hy)
  · exact fun i j ha hw => mix_pos hu hv huv (h.q_pos i j ha hw) (h'.q_pos i j ha hw)
  · intro i j ha hw
    rw [total_mix]
    exact mix_pos hu hv huv (h.x_pos i j ha hw) (h'.x_pos i j ha hw)
  · intro i j ha
    rw [total_mix]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hq := weighted_log_mix hu hv huv (hs i).1 (h.q_pos i j ha) (h'.q_pos i j ha)
    have hx := weighted_log_mix hu hv huv (sub_nonneg.mpr (hs i).2)
      (fun hw => h.x_pos i j ha (sub_pos.mp hw)) (fun hw => h'.x_pos i j ha (sub_pos.mp hw))
    have hl := mul_le_mul_of_nonneg_left (h.log_le i j ha) hu
    have hr := mul_le_mul_of_nonneg_left (h'.log_le i j ha) hv
    linarith only [hl, hr, hq, hx, congrArg (fun t => t * c i j) huv]

end CappedCES
end

noncomputable section
namespace CappedCES

def mixEntropy {I : Type} [Fintype I] (s : I → ℝ) (o : ℝ) (z : I → ℝ) :=
  psi (o + ∑ i, s i * z i) - ∑ i, s i * psi (z i)

theorem continuous_ent : Continuous psi :=
  Real.continuous_mul_log.sub continuous_id

theorem convex_ent : ConvexOn ℝ (Set.Ici (0 : ℝ)) psi :=
  Real.convexOn_mul_log.sub (concaveOn_id (convex_Ici _))

/-- The perspective of the function x ↦ x log x on pairs with x = 0 if t = 0. -/
def perspective (t x : ℝ) := x * Real.log x - x * Real.log t

private lemma perspective_scale (t z : ℝ) :
    perspective t (t * z) = t * (z * Real.log z) := by
  by_cases ht : t = 0
  · simp [ht, perspective]
  by_cases hz : z = 0
  · simp [hz, perspective]
  rw [perspective, Real.log_mul ht hz]
  ring

private lemma perspective_div {t x : ℝ} (h : t = 0 → x = 0) :
    t * (x / t) = x := by
  by_cases ht : t = 0
  · simp [ht, h ht]
  exact mul_div_cancel₀ x ht

private lemma perspective_sum {u v x y : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    perspective (u + v) (u * x + v * y) ≤ u * (x * Real.log x) + v * (y * Real.log y) := by
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, perspective]
  have hj := (convexOn_iff_div.mp Real.convexOn_mul_log).2
    (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) hu hv h
  simp only [smul_eq_mul, div_mul_eq_mul_div, ← add_div] at hj
  rw [← div_mul_eq_mul_div] at hj
  have he := perspective_scale (u + v) ((u * x + v * y) / (u + v))
  rw [mul_div_cancel₀ _ h.ne'] at he
  rw [he, mul_comm]
  exact (le_div_iff₀ h).mp hj

theorem perspective_mix {a b t u x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (htx : t = 0 → x = 0) (huy : u = 0 → y = 0) :
    perspective (a * t + b * u) (a * x + b * y) ≤
      a * perspective t x + b * perspective u y := by
  have h := perspective_sum (mul_nonneg ha ht) (mul_nonneg hb hu)
    (div_nonneg hx ht) (div_nonneg hy hu)
  rw [mul_assoc a, mul_assoc b, perspective_div htx, perspective_div huy,
    mul_assoc a, mul_assoc b, ← perspective_scale, ← perspective_scale,
    perspective_div htx, perspective_div huy] at h
  exact h

variable {I : Type} [Fintype I]

private def shiftedTotal (s : I → ℝ) (o : ℝ) (z : I → ℝ) := o + ∑ i, s i * z i

private lemma mix_eq (s : I → ℝ) (o : ℝ) (z : I → ℝ) :
    mixEntropy s o z = psi o - (perspective (shiftedTotal s o z) o +
      ∑ i, s i * perspective (shiftedTotal s o z) (z i)) := by
  simp only [mixEntropy, shiftedTotal, psi, perspective, mul_sub, Finset.sum_sub_distrib,
    ← mul_assoc, ← Finset.sum_mul]
  ring

theorem mix_concave (s : I → ℝ) (o : ℝ) (hs : ∀ i, 0 ≤ s i) (ho : 0 ≤ o) :
    ConcaveOn ℝ {z : I → ℝ | ∀ i, 0 ≤ z i} (mixEntropy s o) := by
  have hsum {z : I → ℝ} (hz : ∀ i, 0 ≤ z i) : o ≤ shiftedTotal s o z :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_nonneg (hs i) (hz i))
  have hzero {z : I → ℝ} (hz : ∀ i, 0 ≤ z i) {i : I} (hi : 0 < s i)
      (h : shiftedTotal s o z = 0) : z i = 0 := by
    have hle : s i * z i ≤ ∑ j, s j * z j :=
      Finset.single_le_sum (f := fun j => s j * z j)
        (fun j _ => mul_nonneg (hs j) (hz j)) (Finset.mem_univ i)
    apply le_antisymm _ (hz i)
    apply nonpos_of_mul_nonpos_right _ hi
    unfold shiftedTotal at h
    linarith
  constructor
  · intro x hx y hy a b ha hb _ i
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  intro x hx y hy a b ha hb hab
  have ht := ho.trans (hsum hx)
  have hu := ho.trans (hsum hy)
  have hoff : a * o + b * o = o := by rw [← add_mul, hab, one_mul]
  have htotal : shiftedTotal s o (a • x + b • y) = a * shiftedTotal s o x + b * shiftedTotal s o y := by
    simp only [shiftedTotal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    simp only [show ∀ i, s i * (a * x i) = a * (s i * x i) from fun i => mul_left_comm _ _ _,
        show ∀ i, s i * (b * y i) = b * (s i * y i) from fun i => mul_left_comm _ _ _]
    linarith only [hoff]
  have hconst := perspective_mix ha hb ht hu ho ho
    (fun h => le_antisymm ((hsum hx).trans_eq h) ho)
    (fun h => le_antisymm ((hsum hy).trans_eq h) ho)
  rw [hoff] at hconst
  have hterms : (∑ i, s i * perspective (a * shiftedTotal s o x + b * shiftedTotal s o y)
      (a * x i + b * y i)) ≤
      a * (∑ i, s i * perspective (shiftedTotal s o x) (x i)) +
      b * (∑ i, s i * perspective (shiftedTotal s o y) (y i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases (hs i).eq_or_lt with hi | hi
    · simp [← hi]
    rw [mul_left_comm a (s i), mul_left_comm b (s i), ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (perspective_mix ha hb ht hu (hx i) (hy i) (hzero hx hi) (hzero hy hi)) hi.le
  simp only [mix_eq, htotal, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [hconst, hterms, congrArg (fun c => c * psi o) hab]

end CappedCES
end

noncomputable section
namespace CappedCES

variable {u v : ℝ}

private lemma objRel {x t : ℝ} (h : t = 0 → x = 0) :
    rel x t = perspective t x := by
  by_cases hx : x = 0
  · simp [hx, rel, perspective]
  rw [rel, Real.log_div hx (mt h hx), mul_sub, perspective]

private lemma objScale {x t : ℝ} (h : t = 0 → x = 0) (hz : u * t = 0) :
    u * x = 0 := by
  rcases mul_eq_zero.mp hz with hu | ht
  · exact mul_eq_zero.mpr (.inl hu)
  · exact mul_eq_zero.mpr (.inr (h ht))

private lemma objRelMix {t r x y : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (htx : t = 0 → x = 0) (hry : r = 0 → y = 0) :
    rel (u * x + v * y) (u * t + v * r) ≤ u * rel x t + v * rel y r := by
  have hz : u * t + v * r = 0 → u * x + v * y = 0 := by
    intro he
    have ht0 : u * t = 0 := by linarith only [he, mul_nonneg hu ht, mul_nonneg hv hr]
    have hr0 : v * r = 0 := by linarith only [he, ht0]
    rw [objScale htx ht0, objScale hry hr0, add_zero]
  rw [objRel hz, objRel htx, objRel hry]
  exact perspective_mix hu hv ht hr hx hy htx hry

private lemma objAdd {x x₁ x₂ y y₁ y₂ : ℝ}
    (hx : x ≤ u * x₁ + v * x₂) (hy : y ≤ u * y₁ + v * y₂) :
    x + y ≤ u * (x₁ + y₁) + v * (x₂ + y₂) := by
  rw [mul_add, mul_add, add_add_add_comm]
  exact add_le_add hx hy

private lemma objSum {K : Type} [Fintype K] {f g k : K → ℝ}
    (h : ∀ i, f i ≤ u * g i + v * k i) :
    ∑ i, f i ≤ u * (∑ i, g i) + v * (∑ i, k i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => h i

private lemma objLinear {K : Type} [Fintype K] (w x y : K → ℝ) :
    (∑ i, w i * (u * x i + v * y i)) =
      u * (∑ i, w i * x i) + v * (∑ i, w i * y i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {I J : Type} [Fintype I]

private lemma objTotal (b b' : I → J → ℝ) (j : J) :
    total (u • b + v • b') j = u * total b j + v * total b' j := by
  simp only [total, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    Finset.mul_sum]

private lemma objOffset (s : I → ℝ) (b b' : I → J → ℝ) (j : J) :
    offset s (u • b + v • b') j = u * offset s b j + v * offset s b' j :=
  objLinear (u := u) (v := v) (fun i => 1 - s i) (fun i => b i j) (fun i => b' i j)

private lemma objBalance (s : I → ℝ) (q q' : I → J → ℝ) (j : J) (huv : u + v = 1) :
    balance s (u • q + v • q') j = u * balance s q j + v * balance s q' j := by
  unfold balance
  rw [mul_sub, mul_sub, mul_one, mul_one, sub_add_sub_comm, huv,
    ← objLinear s (fun i => q i j) (fun i => q' i j)]
  rfl

private lemma objOffsetNonneg {s : I → ℝ} {a b : I → J → ℝ} (hs : weights s)
    (hb : b ∈ cone a) (j : J) : 0 ≤ offset s b j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hs i).2) (hb.1 i j)

private lemma objZero {x t : ℝ} (hx : 0 ≤ x) (h : 0 < x → 0 < t) (ht : t = 0) :
    x = 0 :=
  le_antisymm (le_of_not_gt fun hp => (h hp).ne' ht) hx

theorem Allowed.objective_mix {I J : Type} [Fintype I] [Fintype J] {s : I → ℝ}
    {a c : I → J → ℝ} {B : I → ℝ} {R : J → ℝ} {b q b' q' : I → J → ℝ}
    {l l' : I → ℝ} {m m' : J → ℝ}
    (h : Allowed s a c B R b q l m) (h' : Allowed s a c B R b' q' l' m')
    (hs : weights s) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    objective s c B R (u • b + v • b') (u • q + v • q') (u • l + v • l') (u • m + v • m') ≤
      u * objective s c B R b q l m + v * objective s c B R b' q' l' m' := by
  unfold objective
  refine objAdd (objAdd ?_ ?_) (objSum fun j => objAdd (objSum fun i => ?_) ?_)
  · exact (objLinear (u := u) (v := v) B l l').le
  · exact (objLinear (u := u) (v := v) R m m').le
  · rw [objTotal]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hx := h.mem.1.1 i j
    have hy := h'.mem.1.1 i j
    have hr := objRelMix hu hv (total_nonneg h.mem.1 j) (total_nonneg h'.mem.1 j) hx hy
      (fun he => le_antisymm ((le_total h.mem.1 i j).trans_eq he) hx)
      (fun he => le_antisymm ((le_total h'.mem.1 i j).trans_eq he) hy)
    linarith only [mul_le_mul_of_nonneg_left hr (hs i).1]
  · rw [objOffset, objBalance s q q' j huv]
    have hx := objOffsetNonneg hs h.mem.1 j
    have hy := objOffsetNonneg hs h'.mem.1 j
    exact objRelMix hu hv (h.remainder j) (h'.remainder j) hx hy
      (objZero hx (h.denominator j)) (objZero hy (h'.denominator j))

end CappedCES
end

noncomputable section
namespace CappedCES

def divGap (u v : ℝ) := rel u v - u + v

theorem divGap_sign {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 < u → 0 < v) :
    0 ≤ divGap u v ∧ (divGap u v = 0 ↔ u = v) := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [divGap, rel, hv, eq_comm]
  by_cases he : u = v
  · subst v
    simp [divGap, rel, hu.ne']
  have hp := hd hu
  have hn : v / u ≠ 1 := fun h => he ((div_eq_one_iff_eq hu.ne').mp h).symm
  have ht := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (div_pos hp hu) hn) hu
  rw [mul_sub, mul_div_cancel₀ _ hu.ne', Real.log_div hp.ne' hu.ne'] at ht
  have hg : 0 < divGap u v := by
    unfold divGap rel
    rw [Real.log_div hu.ne' hp.ne']
    linarith
  exact ⟨hg.le, iff_of_false hg.ne' he⟩

private theorem gap_rel_product {u x v : ℝ} (hu : 0 ≤ u)
    (hx : 0 < u → 0 < x) (hv : 0 < u → 0 < v) :
    rel u (x * v) = rel u x - u * Real.log v := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [rel]
  unfold rel
  rw [Real.log_div hu.ne' (mul_pos (hx hu) (hv hu)).ne', Real.log_div hu.ne' (hx hu).ne',
    Real.log_mul (hx hu).ne' (hv hu).ne']
  ring

variable {I J : Type} [Fintype I] [Fintype J] {s : I → ℝ}
  {a c b q : I → J → ℝ} {B l : I → ℝ} {R m : J → ℝ}

private theorem gap_edge (h : Allowed s a c B R b q l m) (hs : weights s) (i : I) (j : J) :
    b i j * (l i + m j + s i * Real.log (q i j) +
      (1 - s i) * Real.log (total b j) - c i j) +
      s i * divGap (b i j) (total b j * q i j) =
    l i * b i j + m j * b i j + (s i * rel (b i j) (total b j) - c i j * b i j) +
      (1 - s i) * b i j * Real.log (total b j) +
      (1 - s i) * b i j - b i j + total b j * (s i * q i j) := by
  rcases (hs i).1.eq_or_lt with hz | hp
  · rw [← hz]
    ring
  have hx : 0 < b i j → 0 < total b j := fun hb => hb.trans_le (le_total h.mem.1 i j)
  have hq : 0 < b i j → 0 < q i j :=
    fun hb => h.q_pos i j (fun ha => hb.ne' (h.mem.1.2 i j ha)) hp
  unfold divGap
  rw [gap_rel_product (h.mem.1.1 i j) hx hq]
  ring

private theorem gap_remainder (h : Allowed s a c B R b q l m) (hs : weights s) (j : J) :
    divGap (offset s b j) (total b j * balance s q j) =
      rel (offset s b j) (balance s q j) - offset s b j * Real.log (total b j) -
      offset s b j + total b j * balance s q j := by
  have ho : 0 ≤ offset s b j := Finset.sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.mpr (hs i).2) (h.mem.1.1 i j)
  have hle : offset s b j ≤ total b j := Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_left (h.mem.1.1 i j) (sub_le_self _ (hs i).1)
  unfold divGap
  rw [mul_comm (total b j), gap_rel_product ho (h.denominator j) (fun hp => hp.trans_le hle)]

private theorem gap_column (h : Allowed s a c B R b q l m) (hs : weights s) (j : J) :
    (∑ i, (b i j * (l i + m j + s i * Real.log (q i j) +
      (1 - s i) * Real.log (total b j) - c i j) +
      s i * divGap (b i j) (total b j * q i j))) +
      divGap (offset s b j) (total b j * balance s q j) =
    (∑ i, l i * b i j) + m j * total b j +
      ((∑ i, (s i * rel (b i j) (total b j) - c i j * b i j)) +
      rel (offset s b j) (balance s q j)) := by
  rw [gap_remainder h hs j]
  simp only [gap_edge h hs, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  unfold offset total balance
  ring

theorem Allowed.gap (h : Allowed s a c B R b q l m) (hs : weights s) :
    objective s c B R b q l m =
      (∑ i, l i * (B i - row b i)) + (∑ j, m j * (R j - total b j)) +
      ∑ j, ((∑ i, (b i j * (l i + m j + s i * Real.log (q i j) +
        (1 - s i) * Real.log (total b j) - c i j) +
        s i * divGap (b i j) (total b j * q i j))) +
        divGap (offset s b j) (total b j * balance s q j)) := by
  simp only [gap_column h hs]
  simp only [objective, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have hr : (∑ i, l i * row b i) = ∑ j, ∑ i, l i * b i j := by
    simp only [row, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hr]
  simp_rw [mul_comm (B _) (l _), mul_comm (R _) (m _)]
  ring

end CappedCES
end

noncomputable section
namespace CappedCES

private theorem sum_slack {α : Type} [Fintype α] {f : α → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ ∑ i, f i ∧ ((∑ i, f i) = 0 → ∀ i, f i = 0) := by
  refine ⟨Finset.sum_nonneg fun i _ => h i, fun hz i => le_antisymm ?_ (h i)⟩
  exact (Finset.single_le_sum (f := f) (fun k _ => h k) (Finset.mem_univ i)).trans_eq hz

private theorem add_slack {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x + y ∧ (x + y = 0 → x = 0 ∧ y = 0) := by
  refine ⟨add_nonneg hx hy, fun hz => ?_⟩
  exact ⟨le_antisymm ((le_add_of_nonneg_right hy).trans_eq hz) hx,
    le_antisymm ((le_add_of_nonneg_left hx).trans_eq hz) hy⟩

variable {I J : Type} [Fintype I] [Fintype J] {s : I → ℝ}
  {a c b q : I → J → ℝ} {B l : I → ℝ} {R m : J → ℝ}

private theorem slack_parts (h : Allowed s a c B R b q l m) (hs : weights s) :
    0 ≤ objective s c B R b q l m ∧ (objective s c B R b q l m = 0 →
      (∀ i, l i * (B i - row b i) = 0) ∧ (∀ j, m j * (R j - total b j) = 0) ∧
      (∀ i j, 0 < s i → b i j = total b j * q i j) ∧
      ∀ i j, 0 < b i j → c i j = l i + m j + s i * Real.log (q i j) +
        (1 - s i) * Real.log (total b j)) := by
  rw [h.gap hs]
  have hr := sum_slack fun i => mul_nonneg (h.row_nonneg i) (sub_nonneg.mpr (h.mem.2.1 i))
  have hc := sum_slack fun j => mul_nonneg (h.col_nonneg j) (sub_nonneg.mpr (h.mem.2.2 j))
  have hlog (i : I) (j : J) :
      0 ≤ b i j * (l i + m j + s i * Real.log (q i j) +
        (1 - s i) * Real.log (total b j) - c i j) := by
    by_cases ha : a i j = 0
    · simp [h.mem.1.2 i j ha]
    exact mul_nonneg (h.mem.1.1 i j) (sub_nonneg.mpr (h.log_le i j ha))
  have hd (i : I) (j : J) (hp : 0 < s i) :=
    divGap_sign (h.mem.1.1 i j) (mul_nonneg (total_nonneg h.mem.1 j) (h.q_mem.1 i j))
      (fun hb => mul_pos (hb.trans_le (le_total h.mem.1 i j))
        (h.q_pos i j (fun ha => hb.ne' (h.mem.1.2 i j ha)) hp))
  have hw (i : I) (j : J) : 0 ≤ s i * divGap (b i j) (total b j * q i j) := by
    rcases (hs i).1.eq_or_lt with hz | hp
    · simp [← hz]
    exact mul_nonneg hp.le (hd i j hp).1
  have ho (j : J) : 0 ≤ divGap (offset s b j) (total b j * balance s q j) := by
    have hn : 0 ≤ offset s b j := Finset.sum_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (hs i).2) (h.mem.1.1 i j)
    have hl : offset s b j ≤ total b j := Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_left (h.mem.1.1 i j) (sub_le_self _ (hs i).1)
    exact (divGap_sign hn (mul_nonneg (total_nonneg h.mem.1 j) (h.remainder j))
      (fun hp => mul_pos (hp.trans_le hl) (h.denominator j hp))).1
  have he (i : I) (j : J) := add_slack (hlog i j) (hw i j)
  have hi (j : J) := sum_slack fun i => (he i j).1
  have hj (j : J) := add_slack (hi j).1 (ho j)
  have hall := sum_slack fun j => (hj j).1
  have caps := add_slack hr.1 hc.1
  have obj := add_slack caps.1 hall.1
  refine ⟨obj.1, fun hz => ?_⟩
  obtain ⟨hcap, hcol⟩ := obj.2 hz
  obtain ⟨hrow, htot⟩ := caps.2 hcap
  have hedge (i : I) (j : J) := (he i j).2 ((hi j).2 ((hj j).2 (hall.2 hcol j)).1 i)
  refine ⟨hr.2 hrow, hc.2 htot, fun i j hp => ?_, fun i j hb => ?_⟩
  · exact (hd i j hp).2.mp ((mul_eq_zero.mp (hedge i j).2).resolve_left hp.ne')
  · exact (sub_eq_zero.mp ((mul_eq_zero.mp (hedge i j).1).resolve_left hb.ne')).symm

theorem Allowed.nonneg (h : Allowed s a c B R b q l m) (hs : weights s) :
    0 ≤ objective s c B R b q l m :=
  (slack_parts h hs).1

theorem Allowed.tight (h : Allowed s a c B R b q l m) (hs : weights s)
    (hz : objective s c B R b q l m = 0) :
    (∀ i, l i * (B i - row b i) = 0) ∧ (∀ j, m j * (R j - total b j) = 0) ∧
    (∀ i j, 0 < s i → b i j = total b j * q i j) ∧
    ∀ i j, 0 < b i j → c i j = l i + m j + s i * Real.log (q i j) +
      (1 - s i) * Real.log (total b j) :=
  (slack_parts h hs).2 hz

end CappedCES
end

#print axioms CappedCES.total_nonneg
#print axioms CappedCES.le_total
#print axioms CappedCES.cost_bound
#print axioms CappedCES.mixed_self
#print axioms CappedCES.comparison_swap
#print axioms CappedCES.comparison_self
#print axioms CappedCES.Allowed.mix
#print axioms CappedCES.perspective_mix
#print axioms CappedCES.continuous_ent
#print axioms CappedCES.convex_ent
#print axioms CappedCES.mix_concave
#print axioms CappedCES.Allowed.objective_mix
#print axioms CappedCES.divGap_sign
#print axioms CappedCES.Allowed.gap
#print axioms CappedCES.Allowed.nonneg
#print axioms CappedCES.Allowed.tight
