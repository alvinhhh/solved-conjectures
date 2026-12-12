import CesSpending
import Mathlib.Topology.Sion
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Geometry of the spending region and the linear map of budget and cap usage. -/

noncomputable section
namespace CappedCES

variable {I J : Type}

theorem cone_convex (a : I → J → ℝ) : Convex ℝ (cone a) := by
  intro x hx y hy u v hu hv _
  constructor
  · intro i j
    exact add_nonneg (mul_nonneg hu (hx.1 i j)) (mul_nonneg hv (hy.1 i j))
  · intro i j h
    simp [hx.2 i j h, hy.2 i j h]

theorem cone_zero (a : I → J → ℝ) : (0 : I → J → ℝ) ∈ cone a :=
  ⟨fun _ _ => le_rfl, fun _ _ _ => rfl⟩

variable [Fintype I] [Fintype J]

/-- Row usage followed by column usage, indexed by the disjoint sum. -/
def totals : (I → J → ℝ) →ₗ[ℝ] ((I ⊕ J) → ℝ) where
  toFun b := Sum.elim (row b) (total b)
  map_add' x y := by
    funext k
    cases k <;> simp [row, total, Finset.sum_add_distrib]
  map_smul' u x := by
    funext k
    cases k <;> simp [row, total, Finset.mul_sum]

theorem feasible_geometry (a : I → J → ℝ) (B : I → ℝ) (R : J → ℝ)
    (hb : ∀ i, 0 < B i) (hr : ∀ j, 0 < R j) :
    (feasible a B R).Nonempty ∧ Convex ℝ (feasible a B R) ∧ IsCompact (feasible a B R) := by
  refine ⟨⟨0, cone_zero a, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    simpa [row] using (hb i).le
  · intro j
    simpa [total] using (hr j).le
  · intro x hx y hy u v hu hv huv
    have bound (k : I ⊕ J) (c : ℝ) (h : totals x k ≤ c) (h' : totals y k ≤ c) :
        totals (u • x + v • y) k ≤ c := by
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        _ ≤ u * c + v * c := add_le_add (mul_le_mul_of_nonneg_left h hu)
          (mul_le_mul_of_nonneg_left h' hv)
        _ = c := by rw [← add_mul, huv, one_mul]
    exact ⟨cone_convex a hx.1 hy.1 hu hv huv,
      fun i => bound (.inl i) (B i) (hx.2.1 i) (hy.2.1 i),
      fun j => bound (.inr j) (R j) (hx.2.2 j) (hy.2.2 j)⟩
  · have coord (i : I) (j : J) : Continuous (fun b : I → J → ℝ => b i j) :=
      (continuous_apply j).comp (continuous_apply i)
    refine (isCompact_Icc (a := (0 : I → J → ℝ)) (b := fun _ => R)).of_isClosed_subset ?_ ?_
    · change IsClosed {b : I → J → ℝ | ((∀ i j, 0 ≤ b i j) ∧
        ∀ i j, a i j = 0 → b i j = 0) ∧ (∀ i, row b i ≤ B i) ∧ ∀ j, total b j ≤ R j}
      simp only [Set.ofPred_and, Set.ofPred_forall]
      refine IsClosed.inter (IsClosed.inter ?_ ?_) (IsClosed.inter ?_ ?_)
      · exact isClosed_iInter fun i => isClosed_iInter fun j =>
          isClosed_le continuous_const (coord i j)
      · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_eq (coord i j) continuous_const
      · exact isClosed_iInter fun i =>
          isClosed_le (continuous_finsetSum _ fun j _ => coord i j) continuous_const
      · exact isClosed_iInter fun j =>
          isClosed_le (continuous_finsetSum _ fun i _ => coord i j) continuous_const
    · intro b h
      exact ⟨h.1.1, fun i j => (le_total h.1 i j).trans (h.2.2 j)⟩

theorem dual_cost (m : I ⊕ J → ℝ) (z b : I → J → ℝ) :
    (∑ k, m k * (totals z k - totals b k)) =
      ∑ j, ∑ i, (m (.inl i) + m (.inr j)) * (z i j - b i j) := by
  rw [Fintype.sum_sum_type]
  change (∑ i, m (.inl i) * (row z i - row b i)) +
    (∑ j, m (.inr j) * (total z j - total b j)) = _
  simp only [row, total, ← Finset.sum_sub_distrib, Finset.mul_sum, add_mul,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]

end CappedCES
end

namespace CappedCES

theorem comparison_winner {E : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (K : Set E) (D : E → E → ℝ)
    (hne : K.Nonempty) (hc : Convex ℝ K) (hk : IsCompact K)
    (ha : ∀ z b, D z b = -D b z) (hcont : Continuous (fun p : E × E => D p.1 p.2))
    (hconc : ∀ b ∈ K, ConcaveOn ℝ K (fun z => D z b)) :
    ∃ b ∈ K, ∀ z ∈ K, D z b ≤ 0 := by
  have hconv : ∀ z ∈ K, QuasiconvexOn ℝ K (fun b => D z b) := by
    intro z hz
    rw [show (fun b => D z b) = -(fun b => D b z) from funext (ha z)]
    exact (hconc z hz).neg.quasiconvexOn
  obtain ⟨b, hb, w, hw, hs⟩ := Sion.exists_isSaddlePointOn (f := fun b z => D z b)
    hne hc hk
    (fun z _ => (hcont.comp (Continuous.prodMk_right z)).continuousOn.lowerSemicontinuousOn)
    hconv hc hne hk
    (fun b _ => (hcont.comp (Continuous.prodMk_left b)).continuousOn.upperSemicontinuousOn)
    (fun b hb => (hconc b hb).quasiconcaveOn)
  refine ⟨b, hb, fun z hz => (hs w hw z hz).trans ?_⟩
  exact le_of_not_gt fun h => (ne_of_gt ((neg_lt_zero.mpr h).trans h)) (ha w w)

end CappedCES

section
open scoped Topology

namespace CappedCES

private theorem strictCombination {a c u v x y : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1) (hu : u < x) (hv : v < y) :
    a * u + c * v < a * x + c * y := by
  have hp : 0 < a • (x - u) + c • (y - v) :=
    convex_Ioi (𝕜 := ℝ) 0 (sub_pos.mpr hu) (sub_pos.mpr hv) ha hc hac
  simp only [smul_eq_mul] at hp
  linarith only [hp]

private theorem weakBound {K : Type} (L : StrongDual ℝ ((K → ℝ) × ℝ))
    (x : K → ℝ) (r : ℝ)
    (hs : ∀ y : (K → ℝ) × ℝ, (∀ k, x k < y.1 k) → r < y.2 → 0 < L y) :
    0 ≤ L (x, r) := by
  let d : (K → ℝ) × ℝ := (fun _ => 1, 1)
  have hcont : Continuous (fun t : ℝ => L ((x, r) + t • d)) :=
    L.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hlim := hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
  change Filter.Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (L ((x, r) + (0 : ℝ) • d))) at hlim
  rw [zero_smul, add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  exact (hs _ (fun k => by simp [d, ht']) (by simp [d, ht'])).le

/-- A strictly feasible origin gives nonnegative complementary multipliers
for a concave objective with finitely many linear inequality constraints. -/
theorem multipliers {E K : Type} [AddCommGroup E] [Module ℝ E] [Fintype K]
    (P : Set E) (A : E →ₗ[ℝ] (K → ℝ)) (h : K → ℝ) (f : E → ℝ) (b : E)
    (hP : Convex ℝ P) (hz : 0 ∈ P) (hh : ∀ k, 0 < h k)
    (hf : ConcaveOn ℝ P f) (hb : b ∈ P) (hfeas : ∀ k, A b k ≤ h k)
    (hopt : ∀ z ∈ P, (∀ k, A z k ≤ h k) → f z ≤ f b) :
    ∃ m : K → ℝ, (∀ k, 0 ≤ m k) ∧ (∀ k, m k * (h k - A b k) = 0) ∧
      ∀ z ∈ P, f z - f b ≤ ∑ k, m k * (A z k - A b k) := by
  classical
  let T : Set ((K → ℝ) × ℝ) :=
    {x | ∃ z : P, (∀ k, A z k - h k < x.1 k) ∧ f b - f z < x.2}
  have hop : IsOpen T := by
    simp only [T, Set.ofPred_exists, Set.ofPred_and, Set.ofPred_forall]
    refine isOpen_iUnion fun z => IsOpen.inter (isOpen_iInter_of_finite fun k => ?_) ?_
    · exact isOpen_lt continuous_const ((continuous_apply k).comp continuous_fst)
    · exact isOpen_lt continuous_const continuous_snd
  have hcv : Convex ℝ T := by
    rintro x ⟨u, hu, hu'⟩ y ⟨v, hv, hv'⟩ a c ha hc hac
    refine ⟨⟨a • u.val + c • v.val, hP u.property v.property ha hc hac⟩, ?_, ?_⟩
    · intro k
      change A (a • u.val + c • v.val) k - h k < a * x.1 k + c * y.1 k
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith only [strictCombination ha hc hac (hu k) (hv k),
        congrArg (fun t => t * h k) hac]
    · change f b - f (a • u.val + c • v.val) < a * x.2 + c * y.2
      have hconc := hf.2 u.property v.property ha hc hac
      simp only [smul_eq_mul] at hconc
      linarith only [strictCombination ha hc hac hu' hv', hconc,
        congrArg (fun t => t * f b) hac]
  have hout : (0 : (K → ℝ) × ℝ) ∉ T := by
    rintro ⟨z, hA, hfb⟩
    exact (sub_neg.mp hfb).not_ge (hopt z z.property fun k => (sub_neg.mp (hA k)).le)
  obtain ⟨l, hl⟩ := geometric_hahn_banach_point_open hcv hop hout
  rw [map_zero] at hl
  have hl1 : 0 < l (0, 1) := by
    let t := max 1 (f b - f 0 + 1)
    have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hp : 0 < l ((0 : K → ℝ), t) := by
      refine hl _ ⟨⟨0, hz⟩, fun k => ?_, ?_⟩
      · simpa using (sub_neg.mpr (hh k) : (0 : ℝ) - h k < 0)
      · exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have he : ((0 : K → ℝ), t) = t • ((0 : K → ℝ), (1 : ℝ)) := by simp
    rw [he, map_smul, smul_eq_mul] at hp
    exact pos_of_mul_pos_right hp ht.le
  let L : StrongDual ℝ ((K → ℝ) × ℝ) := (l (0, 1))⁻¹ • l
  have hL1 : L (0, 1) = 1 := by
    change (l (0, 1))⁻¹ * l (0, 1) = 1
    exact inv_mul_cancel₀ hl1.ne'
  have hL (z : E) (hz' : z ∈ P) (x : K → ℝ) (r : ℝ)
      (hx : ∀ k, A z k - h k ≤ x k) (hr : f b - f z ≤ r) : 0 ≤ L (x, r) := by
    apply weakBound
    intro y hy hy'
    exact mul_pos (inv_pos.mpr hl1)
      (hl y ⟨⟨z, hz'⟩, fun k => (hx k).trans_lt (hy k), hr.trans_lt hy'⟩)
  let e : K → (K → ℝ) × ℝ := fun k => (Pi.single k 1, 0)
  let m := fun k => L (e k)
  have hm (k : K) : 0 ≤ m k := by
    refine hL b hb (Pi.single k 1) 0 (fun j => (sub_nonpos.mpr (hfeas j)).trans ?_)
      (sub_self _).le
    rw [Pi.single_apply]
    split
    · exact zero_le_one
    · exact le_rfl
  have hrepr (x : K → ℝ) (r : ℝ) : L (x, r) = (∑ k, m k * x k) + r := by
    have hd : (x, r) = (∑ k, x k • e k) + r • ((0 : K → ℝ), (1 : ℝ)) := by
      ext <;> simp [e, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hd, map_add, map_sum, map_smul, hL1, smul_eq_mul, mul_one]
    apply congrArg (· + r)
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hbound (z : E) (hz' : z ∈ P) :
      f z - f b ≤ ∑ k, m k * (A z k - h k) := by
    have hw := hL z hz' (A z - h) (f b - f z) (fun _ => le_rfl) le_rfl
    rw [hrepr] at hw
    simp only [Pi.sub_apply] at hw
    linarith only [hw]
  have hcomp (k : K) : m k * (h k - A b k) = 0 := by
    have hsum : ∑ j, m j * (h j - A b j) = 0 := by
      apply le_antisymm _ (Finset.sum_nonneg fun j _ =>
        mul_nonneg (hm j) (sub_nonneg.mpr (hfeas j)))
      have hw := hbound b hb
      rw [sub_self] at hw
      simpa only [← Finset.sum_neg_distrib, ← mul_neg, neg_sub, neg_zero] using neg_le_neg hw
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (hm j) (sub_nonneg.mpr (hfeas j)))).mp hsum k (Finset.mem_univ _)
  refine ⟨m, hm, hcomp, fun z hz' => (hbound z hz').trans_eq ?_⟩
  apply Finset.sum_congr rfl
  intro k _
  linarith only [hcomp k]

end CappedCES
end

noncomputable section
namespace CappedCES

variable {I J : Type}

def posted (a c : I → J → ℝ) (l : I → ℝ) (m : J → ℝ) (i : I) (j : J) :=
  if a i j = 0 then 0 else Real.exp (c i j - (l i + m j))

variable [Fintype I] [Fintype J]

/-- The global comparison after charging for both resource constraints. -/
structure PricedOpt (s : I → ℝ) (a c : I → J → ℝ) (B : I → ℝ) (R : J → ℝ)
    (b : I → J → ℝ) (l : I → ℝ) (m : J → ℝ) : Prop where
  mem : b ∈ feasible a B R
  row_nonneg : ∀ i, 0 ≤ l i
  col_nonneg : ∀ j, 0 ≤ m j
  row_eq : ∀ i, l i * (B i - row b i) = 0
  col_eq : ∀ j, m j * (R j - total b j) = 0
  optimum : ∀ z ∈ cone a, comparison s c z b ≤
    ∑ j, ∑ i, (l i + m j) * (z i j - b i j)

end CappedCES
end

/-! Concavity of the crossing comparison and existence of a priced optimum. -/
noncomputable section
namespace CappedCES

variable {I J : Type} [Fintype I] [Fintype J]

theorem continuous_comparison (s : I → ℝ) (c : I → J → ℝ) :
    Continuous (fun z : (I → J → ℝ) × (I → J → ℝ) => comparison s c z.1 z.2) := by
  have coord (i : I) (j : J) : Continuous (fun b : I → J → ℝ => b i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hmix (j : J) : Continuous (fun z : (I → J → ℝ) × (I → J → ℝ) => mixed s z.1 z.2 j) :=
    continuous_finsetSum _ fun i _ =>
      (continuous_const.mul ((coord i j).comp continuous_fst)).add
        (continuous_const.mul ((coord i j).comp continuous_snd))
  refine continuous_finsetSum _ fun j _ =>
    Continuous.sub (Continuous.add (continuous_finsetSum _ fun i _ => ?_)
      (continuous_ent.comp (hmix j))) (continuous_ent.comp ((hmix j).comp continuous_swap))
  exact (continuous_const.mul (((coord i j).comp continuous_fst).sub
    ((coord i j).comp continuous_snd))).sub (continuous_const.mul
    ((continuous_ent.comp ((coord i j).comp continuous_fst)).sub
      (continuous_ent.comp ((coord i j).comp continuous_snd))))

omit [Fintype J] in
private theorem mixed_nonneg {a b z : I → J → ℝ} {s : I → ℝ} (hs : weights s)
    (hb : b ∈ cone a) (hz : z ∈ cone a) (j : J) : 0 ≤ mixed s b z j :=
  Finset.sum_nonneg fun i _ => add_nonneg (mul_nonneg (hs i).1 (hb.1 i j))
    (mul_nonneg (sub_nonneg.mpr (hs i).2) (hz.1 i j))

omit [Fintype J] in
private theorem mixed_right (s : I → ℝ) (b z w : I → J → ℝ) (j : J)
    {u v : ℝ} (huv : u + v = 1) :
    mixed s b (u • z + v • w) j = u * mixed s b z j + v * mixed s b w j := by
  simp only [mixed, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  linarith only [congrArg (fun t => t * (s i * b i j)) huv]

omit [Fintype J] in
private theorem mixed_entropy (s : I → ℝ) (b z : I → J → ℝ) (j : J) :
    mixEntropy s (offset s b j) (fun i => z i j) =
      psi (mixed s z b j) - ∑ i, s i * psi (z i j) := by
  unfold mixEntropy mixed offset
  rw [Finset.sum_add_distrib, add_comm]

omit [Fintype J] in
private theorem linear_column (s : I → ℝ) (c b z w : I → J → ℝ) (j : J)
    {u v : ℝ} (huv : u + v = 1) :
    let F := fun y : I → J → ℝ => ∑ i, (c i j * (y i j - b i j) + s i * psi (b i j))
    F (u • z + v • w) = u * F z + v * F w := by
  dsimp only
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  linarith only [congrArg (fun t => t * (c i j * b i j - s i * psi (b i j))) huv]

theorem concave_comparison {s : I → ℝ} (hs : weights s)
    (a c b : I → J → ℝ) (hb : b ∈ cone a) :
    ConcaveOn ℝ (cone a) (fun z => comparison s c z b) := by
  refine ⟨cone_convex a, ?_⟩
  intro z hz w hw u v hu hv huv
  simp only [comparison, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have ho : 0 ≤ offset s b j :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hs i).2) (hb.1 i j)
  have e := (mix_concave s (offset s b j) (fun i => (hs i).1) ho).2
    (x := fun i => z i j) (y := fun i => w i j)
    (fun i => hz.1 i j) (fun i => hw.1 i j) hu hv huv
  change u * mixEntropy s (offset s b j) (fun i => z i j) +
    v * mixEntropy s (offset s b j) (fun i => w i j) ≤
    mixEntropy s (offset s b j) (fun i => (u • z + v • w) i j) at e
  rw [mixed_entropy, mixed_entropy, mixed_entropy] at e
  have g := convex_ent.2 (Set.mem_Ici.mpr (mixed_nonneg hs hb hz j))
    (Set.mem_Ici.mpr (mixed_nonneg hs hb hw j)) hu hv huv
  simp only [smul_eq_mul, ← mixed_right s b z w j huv] at g
  have k := linear_column s c b z w j huv
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib] at k ⊢
  linarith only [e, g, k]

theorem priced_exists {s : I → ℝ} (hs : weights s) (a c : I → J → ℝ)
    (B : I → ℝ) (R : J → ℝ) (hb : ∀ i, 0 < B i) (hr : ∀ j, 0 < R j) :
    ∃ b l m, PricedOpt s a c B R b l m := by
  obtain ⟨hne, hc, hk⟩ := feasible_geometry a B R hb hr
  have hc' (b : I → J → ℝ) (h : b ∈ feasible a B R) :
      ConcaveOn ℝ (feasible a B R) (fun z => comparison s c z b) :=
    (concave_comparison hs a c b h.1).subset (fun _ hx => hx.1) hc
  obtain ⟨b, h, opt⟩ := comparison_winner (feasible a B R) (comparison s c)
    hne hc hk (comparison_swap s c) (continuous_comparison s c) hc'
  have hp : ∀ k, 0 < Sum.elim B R k := by
    rintro (i|j)
    · exact hb i
    · exact hr j
  have hf : ∀ k, totals b k ≤ Sum.elim B R k := by
    rintro (i|j)
    · exact h.2.1 i
    · exact h.2.2 j
  obtain ⟨d, hd, deq, best⟩ := multipliers (cone a) totals (Sum.elim B R)
    (fun z => comparison s c z b) b (cone_convex a) (cone_zero a) hp
    (concave_comparison hs a c b h.1) h.1 hf (fun z hz ht => by
      rw [comparison_self]
      exact opt z ⟨hz, fun i => ht (.inl i), fun j => ht (.inr j)⟩)
  refine ⟨b, fun i => d (.inl i), fun j => d (.inr j), h,
    fun i => hd (.inl i), fun j => hd (.inr j), fun i => deq (.inl i),
    fun j => deq (.inr j), ?_⟩
  intro z hz
  have e := best z hz
  rw [comparison_self, sub_zero, dual_cost] at e
  exact e

end CappedCES
end

noncomputable section
namespace CappedCES

variable {I J : Type} [Fintype I] [Fintype J]
  {s : I → ℝ} {a c b : I → J → ℝ} {B l : I → ℝ} {R m : J → ℝ}

/-- Replace one column, charging both prices on each change in spending. -/
private theorem PricedOpt.column (h : PricedOpt s a c B R b l m) (j : J) (d : I → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hz : ∀ i, a i j = 0 → d i = 0) :
    (∑ i, ((c i j - (l i + m j)) * (d i - b i j) - s i * (psi (d i) - psi (b i j))))
      + psi (total b j + ∑ i, s i * (d i - b i j))
      - psi (total b j + ∑ i, (1 - s i) * (d i - b i j)) ≤ 0 := by
  classical
  let z := fun i k => if k = j then d i else b i k
  have hreplace (i : I) : z i j = d i := by simp [z]
  have hcone : z ∈ cone a := by
    constructor
    · intro i k
      by_cases hk : k = j
      · simpa [z, hk] using hd i
      · simpa [z, hk] using h.mem.1.1 i k
    · intro i k ha
      by_cases hk : k = j
      · subst k
        simpa [z] using hz i ha
      · simpa [z, hk] using h.mem.1.2 i k ha
  have hm₁ : mixed s z b j = total b j + ∑ i, s i * (d i - b i j) := by
    unfold mixed total
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hreplace]
    ring
  have hm₂ : mixed s b z j = total b j + ∑ i, (1 - s i) * (d i - b i j) := by
    unfold mixed total
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hreplace]
    ring
  have hop := h.optimum z hcone
  unfold comparison at hop
  rw [Finset.sum_eq_single j _ (by simp), Finset.sum_eq_single j _ (by simp)] at hop
  · rw [hm₁, hm₂] at hop
    simp only [hreplace, sub_mul, Finset.sum_sub_distrib] at hop ⊢
    linarith only [hop]
  · intro k _ hk
    simp [z, hk]
  · intro k _ hk
    simp [mixed, z, hk]

theorem PricedOpt.single (h : PricedOpt s a c B R b l m) (i : I) (j : J)
    (ha : a i j ≠ 0) (t : ℝ) (ht : 0 ≤ b i j + t) :
    (c i j - (l i + m j)) * t - s i * (psi (b i j + t) - psi (b i j))
      + psi (total b j + s i * t) - psi (total b j + (1 - s i) * t) ≤ 0 := by
  classical
  let d := fun k => if k = i then b i j + t else b k j
  have hd : ∀ k, 0 ≤ d k := by
    intro k
    by_cases hk : k = i
    · simpa [d, hk] using ht
    · simpa [d, hk] using h.mem.1.1 k j
  have hz : ∀ k, a k j = 0 → d k = 0 := by
    intro k hk
    have hki : k ≠ i := by
      rintro rfl
      exact ha hk
    simp [d, hki, h.mem.1.2 k j hk]
  have hop := h.column j d hd hz
  rw [Finset.sum_eq_single i _ (by simp), Finset.sum_eq_single i _ (by simp),
    Finset.sum_eq_single i _ (by simp)] at hop
  · simpa [d] using hop
  all_goals
    intro k _ hk
    simp [d, hk]

theorem PricedOpt.empty (h : PricedOpt s a c B R b l m) (j : J) (hx : total b j = 0)
    (hs : ∀ i, a i j ≠ 0 → s i = 1) : (∑ i, posted a c l m i j) ≤ 1 := by
  let d := fun i => posted a c l m i j
  have hb : ∀ i, b i j = 0 := fun i =>
    le_antisymm ((le_total h.mem.1 i j).trans_eq hx) (h.mem.1.1 i j)
  have hz : ∀ i, a i j = 0 → d i = 0 := fun i hi => by simp [d, posted, hi]
  have hd : ∀ i, 0 ≤ d i := by
    intro i
    by_cases hi : a i j = 0
    · exact (hz i hi).ge
    · simpa [d, posted, hi] using (Real.exp_pos (c i j - (l i + m j))).le
  have hval (i : I) : (c i j - (l i + m j)) * d i - s i * psi (d i) = d i := by
    by_cases hi : a i j = 0
    · simp [hz i hi, psi]
    · simp only [d, posted, ite_eq_right hi, hs i hi, psi, Real.log_exp]
      ring
  have hw (i : I) : s i * d i = d i := by
    by_cases hi : a i j = 0
    · simp [hz i hi]
    · simp [hs i hi]
  have hw' (i : I) : (1 - s i) * d i = 0 := by rw [sub_mul, one_mul, hw, sub_self]
  have hop := h.column j d hd hz
  have hzero : psi 0 = 0 := by simp [psi]
  simp only [hx, hb, hzero, sub_zero, zero_add, hval, hw, hw', Finset.sum_const_zero] at hop
  change (∑ i, d i) ≤ 1
  by_contra hn
  have hgt := lt_of_not_ge hn
  unfold psi at hop
  linarith only [hop, mul_pos (lt_trans zero_lt_one hgt) (Real.log_pos hgt)]

end CappedCES
end

section
open Filter
open scoped Topology

namespace CappedCES

noncomputable def H (u : ℝ) := u * Real.log u - u

private theorem deriv_H {x : ℝ} (hx : 0 < x) : HasDerivAt H (Real.log x) x := by
  have hi := hasDerivAt_id' x
  simpa only [one_mul, mul_inv_cancel₀ hx.ne', add_sub_cancel_right] using!
    (hi.mul (Real.hasDerivAt_log hx.ne')).sub hi

private theorem linear_deriv (a : ℝ) : HasDerivAt (fun t => a * t) a 0 := by
  simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul a

private theorem shifted_H {x : ℝ} (hx : 0 < x) (a : ℝ) :
    HasDerivAt (fun t => H (x + a * t)) (Real.log x * a) 0 :=
  (deriv_H hx).comp_of_eq 0 ((linear_deriv a).const_add x) (by simp)

-- A finite right derivative cannot be dominated by a positive multiple of log t - 1.
private theorem boundary {s d : ℝ} {f : ℝ → ℝ} (hs : s ∈ Set.Icc 0 1)
    (hd : HasDerivAt f d 0) (hf : f 0 = 0)
    (hopt : ∀ t : ℝ, 0 < t → f t ≤ s * H t) : s = 0 ∧ d ≤ 0 := by
  have hlim : Tendsto (fun t => f t / t) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    simpa only [zero_add, hf, sub_zero, smul_eq_mul, div_eq_inv_mul] using
      hd.tendsto_slope_zero_right
  have hbound (m : ℝ) (hm : m < d) (L : ℝ) : m < L * s := by
    have hr : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, hq, hl⟩ := (hr.and
      ((hlim.eventually (lt_mem_nhds hm)).and
        (Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (L + 1))))).exists
    change 0 < t at ht
    change Real.log t < L + 1 at hl
    apply lt_of_lt_of_le hq
    apply (div_le_iff₀ ht).mpr
    calc
      f t ≤ s * H t := hopt t ht
      _ = (Real.log t - 1) * s * t := by unfold H; ring
      _ ≤ L * s * t := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hs.1) ht.le
  constructor
  · by_contra! h
    have hp := lt_of_le_of_ne hs.1 (Ne.symm h)
    have hbad := hbound (d - 1) (by linarith) ((d - 1) / s)
    rw [div_mul_cancel₀ _ hp.ne'] at hbad
    exact lt_irrefl _ hbad
  · by_contra! h
    simpa using hbound 0 h 0

theorem scalar_opt {s b x c : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hb : 0 ≤ b)
    (hbx : b ≤ x) (hx : 0 < x)
    (hopt : ∀ t : ℝ, 0 ≤ b + t →
      c * t - s * (H (b+t) - H b) + H (x+s*t) - H (x+(1-s)*t) ≤ 0) :
    (0 < s → 0 < b) ∧ c ≤ s * Real.log b + (1 - 2*s) * Real.log x ∧
    (0 < b → c = s * Real.log b + (1 - 2*s) * Real.log x) := by
  rcases hb.eq_or_lt with h | hb'
  · subst b
    have hd := ((linear_deriv c).add (shifted_H hx s)).sub (shifted_H hx (1-s))
    obtain ⟨hs0, hle⟩ := boundary (s := s) ⟨hs, hs1⟩ hd (by simp) (by
      intro t ht
      have he := hopt t (by simpa using ht.le)
      simp only [zero_add, show H 0 = 0 by simp [H], sub_zero] at he
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith only [he])
    subst s
    simpa using hle
  · have hx' := lt_of_lt_of_le hb' hbx
    have hd := (deriv_H hb').comp_of_eq 0
      ((hasDerivAt_id' (0 : ℝ)).const_add b) (by simp)
    have hd' := (((linear_deriv c).sub ((hd.sub_const (H b)).const_mul s)).add
      (shifted_H hx' s)).sub (shifted_H hx' (1-s))
    have hmax : IsLocalMax (fun t =>
        c * t - s * (H (b+t) - H b) + H (x+s*t) - H (x+(1-s)*t)) 0 := by
      filter_upwards [lt_mem_nhds (neg_lt_zero.mpr hb')] with t ht
      simpa using hopt t (by linarith)
    have he := hmax.hasDerivAt_eq_zero hd'
    have heq : c = s * Real.log b + (1 - 2*s) * Real.log x := by linarith
    exact ⟨fun _ => hb', heq.le, fun _ => heq⟩

private theorem scale_H {r : ℝ} (hr : 0 ≤ r) {t : ℝ} (ht : 0 < t) :
    H (r*t) = r * H t + r * Real.log r * t := by
  rcases hr.eq_or_lt with h | h
  · subst r
    simp [H]
  unfold H
  rw [Real.log_mul h.ne' ht.ne']
  ring

theorem zero_opt {s c : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hopt : ∀ t : ℝ, 0 ≤ t → c*t - s*H t + H (s*t) - H ((1-s)*t) ≤ 0) :
    s = 1 := by
  have hd := linear_deriv (c + s * Real.log s - (1-s) * Real.log (1-s))
  have hz := boundary (s := 1-s) ⟨sub_nonneg.mpr hs1, sub_le_self _ hs⟩ hd (by simp) (by
    intro t ht
    have he := hopt t ht.le
    rw [scale_H hs ht, scale_H (sub_nonneg.mpr hs1) ht] at he
    linarith)
  exact (sub_eq_zero.mp hz.1).symm

end CappedCES
end

/-! Recovering ordinary column prices from an optimal pairwise comparison. -/
noncomputable section
namespace CappedCES

variable {I J : Type} [Fintype I] [Fintype J] {s : I → ℝ}
  {a b c q : I → J → ℝ} {B l : I → ℝ} {R m : J → ℝ}

omit [Fintype J] in
theorem priceOf_facts (hb : b ∈ cone a) (hq : q ∈ cone a)
    (hz : ∀ j, total b j = 0 → (∑ i, q i j) ≤ 1) :
    priceOf b q ∈ cone a ∧ (∀ i j, priceOf b q i j * total b j = b i j) ∧
      ∀ j, (∑ i, priceOf b q i j) ≤ 1 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j
    unfold priceOf
    split
    · exact hq.1 i j
    · exact div_nonneg (hb.1 i j) (total_nonneg hb j)
  · intro i j ha
    simp [priceOf, hb.2 i j ha, hq.2 i j ha]
  · intro i j
    unfold priceOf
    split
    next e =>
      rw [e, mul_zero]
      exact le_antisymm (hb.1 i j) ((le_total hb i j).trans_eq e)
    next e => exact div_mul_cancel₀ _ e
  · intro j
    by_cases h : total b j = 0
    · simpa only [priceOf, h, ite_true] using hz j h
    · simp only [priceOf, ite_eq_right h, div_eq_mul_inv, ← Finset.sum_mul]
      exact (mul_inv_cancel₀ h).le

theorem PricedOpt.linear_only (h : PricedOpt s a c B R b l m) (hs : weights s)
    (j : J) (hx : total b j = 0) (i : I) (ha : a i j ≠ 0) : s i = 1 := by
  have hb : b i j = 0 := le_antisymm ((le_total h.mem.1 i j).trans_eq hx) (h.mem.1.1 i j)
  apply zero_opt (c := c i j - (l i + m j)) (hs i).1 (hs i).2
  intro t ht
  have k := h.single i j ha t (by simpa [hb] using ht)
  simpa only [hb, hx, zero_add, psi, zero_mul, sub_zero, H] using k

private theorem funded_log {x y t : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hp : 0 < t → 0 < y) :
    t * Real.log y + (1 - 2 * t) * Real.log x =
      t * Real.log (y / x) + (1 - t) * Real.log x := by
  rcases hy.eq_or_lt with h | h
  · have : t = 0 := le_antisymm (le_of_not_gt fun hh => (hp hh).ne h) ht
    simp [this]
  rw [Real.log_div h.ne' hx.ne']
  ring

theorem PricedOpt.quote (h : PricedOpt s a c B R b l m) (hs : weights s)
    (i : I) (j : J) (ha : a i j ≠ 0) :
    let p := priceOf b (posted a c l m) i j
    let w := l i + m j + s i * Real.log p + (1 - s i) * Real.log (total b j)
    (0 < s i → 0 < p) ∧ c i j ≤ w ∧ (0 < b i j → c i j = w) := by
  dsimp only
  rcases (total_nonneg h.mem.1 j).eq_or_lt with hx | hx
  · have he := h.linear_only hs j hx.symm i ha
    simp only [priceOf, ite_eq_left hx.symm, posted, ite_eq_right ha, he, Real.log_exp,
      one_mul, sub_self, zero_mul, add_zero]
    exact ⟨fun _ => Real.exp_pos _, by linarith, fun _ => by linarith⟩
  · obtain ⟨hp, hu, he⟩ := scalar_opt (hs i).1 (hs i).2 (h.mem.1.1 i j)
      (le_total h.mem.1 i j) hx (c := c i j - (l i + m j)) (h.single i j ha)
    have eq := funded_log hx (h.mem.1.1 i j) (hs i).1 hp
    simp only [priceOf, ite_eq_right hx.ne']
    exact ⟨fun e => div_pos (hp e) hx, by linarith only [hu, eq],
      fun e => by linarith only [he e, eq]⟩

theorem PricedOpt.certificate (h : PricedOpt s a c B R b l m) (hs : weights s) :
    Certificate s a c B R b (priceOf b (posted a c l m)) l m := by
  have hq : posted a c l m ∈ cone a := by
    refine ⟨?_, fun i j ha => by simp [posted, ha]⟩
    intro i j
    unfold posted
    split
    · exact le_rfl
    · exact (Real.exp_pos _).le
  obtain ⟨pcone, paid, sum⟩ := priceOf_facts h.mem.1 hq
    (fun j e => h.empty j e (h.linear_only hs j e))
  refine ⟨h.mem, pcone, h.row_nonneg, h.col_nonneg, h.row_eq, h.col_eq, paid, sum,
    fun i j ha => (h.quote hs i j ha).1, ?_, fun i j ha => (h.quote hs i j ha).2.1, ?_⟩
  · intro i j ha hs'
    exact lt_of_le_of_ne (total_nonneg h.mem.1 j)
      (fun e => hs'.ne (h.linear_only hs j e.symm i ha))
  · intro i j hb
    exact (h.quote hs i j (fun e => hb.ne' (h.mem.1.2 i j e))).2.2 hb

theorem certificate_exists {s : I → ℝ} (hs : weights s) (a c : I → J → ℝ)
    (B : I → ℝ) (R : J → ℝ) (hb : ∀ i, 0 < B i) (hr : ∀ j, 0 < R j) :
    ∃ b p l m, Certificate s a c B R b p l m := by
  obtain ⟨b, l, m, h⟩ := priced_exists hs a c B R hb hr
  exact ⟨b, _, l, m, h.certificate hs⟩

end CappedCES
end

/-! The convex program has minimum zero. Every minimizer gives personalized prices. -/
noncomputable section
namespace CappedCES

variable {I J : Type} [Fintype I] [Fintype J] {s : I → ℝ}
    {a b p c q : I → J → ℝ} {B l : I → ℝ} {R m : J → ℝ}

private theorem divGap_diag (u : ℝ) : divGap u u = 0 := by
  by_cases hu : u = 0
  · simp [divGap, rel, hu]
  simp [divGap, rel, div_self hu]

theorem Certificate.remainder_eq (h : Certificate s a c B R b p l m) (j : J) :
    offset s b j = total b j * balance s p j := by
  unfold offset balance
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, mul_sub, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, mul_comm (total b j), h.paid]

theorem Certificate.allowed (h : Certificate s a c B R b p l m) (hs : weights s) :
    Allowed s a c B R b p l m := by
  refine ⟨h.mem, h.p_mem, h.row_nonneg, h.col_nonneg, ?_, ?_, h.p_pos, h.x_pos, h.log_le⟩
  · intro j
    apply sub_nonneg.mpr
    exact le_trans (Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_left (h.p_mem.1 i j) (hs i).2) (h.price_sum j)
  · intro j ho
    rw [h.remainder_eq j] at ho
    exact pos_of_mul_pos_right ho (total_nonneg h.mem.1 j)

theorem Certificate.zero (h : Certificate s a c B R b p l m) (hs : weights s) :
    objective s c B R b p l m = 0 := by
  rw [(h.allowed hs).gap hs]
  simp only [h.row_eq, h.col_eq, Finset.sum_const_zero, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [h.remainder_eq, divGap_diag, add_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_comm (total b j) (p i j), h.paid, divGap_diag, mul_zero, add_zero]
  rcases (h.mem.1.1 i j).eq_or_lt with he | he
  · rw [← he, zero_mul]
  · rw [← h.log_eq i j he, sub_self, mul_zero]

theorem Allowed.recover (h : Allowed s a c B R b q l m) (hs : weights s)
    (hz : objective s c B R b q l m = 0) :
    Certificate s a c B R b (priceOf b q) l m := by
  obtain ⟨he, he', hq, ht⟩ := h.tight hs hz
  have hzero (j : J) (hx : total b j = 0) : (∑ i, q i j) ≤ 1 := by
    have hz' : ∑ i, q i j = ∑ i, s i * q i j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases ha : a i j = 0
      · simp [h.q_mem.2 i j ha]
      have heq : s i = 1 := le_antisymm (hs i).2 (le_of_not_gt fun hlt =>
        (h.x_pos i j ha hlt).ne' hx)
      rw [heq, one_mul]
    rw [hz']
    exact sub_nonneg.mp (h.remainder j)
  obtain ⟨pc, paid, sum⟩ := priceOf_facts h.mem.1 h.q_mem hzero
  have hp (i : I) (j : J) (hw : 0 < s i) : priceOf b q i j = q i j := by
    unfold priceOf
    split
    · rfl
    next hne =>
      rw [hq i j hw, mul_comm, mul_div_cancel_right₀ _ hne]
  have hlog (i : I) (j : J) :
      s i * Real.log (priceOf b q i j) = s i * Real.log (q i j) := by
    rcases (hs i).1.eq_or_lt with hi | hi
    · rw [← hi, zero_mul, zero_mul]
    rw [hp i j hi]
  refine ⟨h.mem, pc, h.row_nonneg, h.col_nonneg, he, he', paid, sum, ?_, h.x_pos, ?_, ?_⟩
  · intro i j ha hw
    rw [hp i j hw]
    exact h.q_pos i j ha hw
  · intro i j ha
    rw [hlog]
    exact h.log_le i j ha
  · intro i j hi
    rw [hlog]
    exact ht i j hi

theorem program {s : I → ℝ} (hs : weights s) (a c : I → J → ℝ)
    (B : I → ℝ) (R : J → ℝ) (hb : ∀ i, 0 < B i) (hr : ∀ j, 0 < R j) :
    (∃ b q l m, Minimizes s a c B R b q l m) ∧
    ∀ b q l m, Minimizes s a c B R b q l m →
      objective s c B R b q l m = 0 ∧ Certificate s a c B R b (priceOf b q) l m := by
  obtain ⟨b, p, l, m, h⟩ := certificate_exists hs a c B R hb hr
  have hu := h.allowed hs
  have hz := h.zero hs
  constructor
  · refine ⟨b, p, l, m, hu, ?_⟩
    intro _ _ _ _ h'
    exact hz.le.trans (h'.nonneg hs)
  · intro b' q' l' m' h'
    have he := le_antisymm ((h'.2 b p l m hu).trans hz.le) (h'.1.nonneg hs)
    exact ⟨he, h'.1.recover hs he⟩

end CappedCES
end

#print axioms CappedCES.cone_convex
#print axioms CappedCES.cone_zero
#print axioms CappedCES.totals
#print axioms CappedCES.feasible_geometry
#print axioms CappedCES.dual_cost
#print axioms CappedCES.comparison_winner
#print axioms CappedCES.multipliers
#print axioms CappedCES.posted
#print axioms CappedCES.PricedOpt
#print axioms CappedCES.continuous_comparison
#print axioms CappedCES.concave_comparison
#print axioms CappedCES.priced_exists
#print axioms CappedCES.PricedOpt.single
#print axioms CappedCES.PricedOpt.empty
#print axioms CappedCES.scalar_opt
#print axioms CappedCES.zero_opt
#print axioms CappedCES.priceOf_facts
#print axioms CappedCES.PricedOpt.linear_only
#print axioms CappedCES.PricedOpt.quote
#print axioms CappedCES.PricedOpt.certificate
#print axioms CappedCES.certificate_exists
#print axioms CappedCES.Certificate.remainder_eq
#print axioms CappedCES.Certificate.allowed
#print axioms CappedCES.Certificate.zero
#print axioms CappedCES.Allowed.recover
#print axioms CappedCES.program
