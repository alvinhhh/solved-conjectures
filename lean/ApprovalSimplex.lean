import ApprovalCore
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Field

namespace ApprovalBound
open Finset
noncomputable section

variable {I C : Type} [Fintype I] [Fintype C]

theorem convex_lot (C : Type) [Fintype C] : Convex ℝ (lot C) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hx.2, hy.2, mul_one, hab]

theorem compact_lot (C : Type) [Fintype C] : IsCompact (lot C) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : C → ℝ)) (b := 1)) ?_ ?_
  · have eq : lot C = (⋂ c, {q : C → ℝ | 0 ≤ q c}) ∩ {q : C → ℝ | ∑ c, q c = 1} := by
      ext
      simp [lot]
    rw [eq]
    exact IsClosed.inter (isClosed_iInter fun c =>
      isClosed_le continuous_const (continuous_apply c)) (isClosed_eq (by fun_prop) continuous_const)
  · intro q hq
    refine ⟨hq.1, fun c => ?_⟩
    change q c ≤ 1
    exact (single_le_sum (f := q) (fun i _ => hq.1 i) (mem_univ c)).trans_eq hq.2

def unitAt [DecidableEq C] (c : C) (d : C) : ℝ := if d = c then 1 else 0

theorem unitAt_mem [DecidableEq C] (c : C) : unitAt c ∈ lot C := by
  refine ⟨fun d => ?_, ?_⟩
  · unfold unitAt
    split <;> norm_num
  · simp [unitAt]

theorem lot_nonempty (C : Type) [Fintype C] [Nonempty C] : (lot C).Nonempty := by
  classical
  exact ⟨_, unitAt_mem (Classical.arbitrary C)⟩

variable (A : I → Finset C)

omit [Fintype I] in
theorem utility_nonneg {x : C → ℝ} (hx : x ∈ lot C) (i : I) :
    0 ≤ utility A x i := sum_nonneg fun c _ => hx.1 c

omit [Fintype I] in
theorem utility_le_one {x : C → ℝ} (hx : x ∈ lot C) (i : I) :
    utility A x i ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ (A i)) (fun c _ _ => hx.1 c)).trans_eq hx.2

omit [Fintype I] [Fintype C] in
theorem utility_mix (a b : ℝ) (x y : C → ℝ) (i : I) :
    utility A (a • x + b • y) i = a * utility A x i + b * utility A y i := by
  simp only [utility, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]

omit [Fintype I] [Fintype C] in
theorem continuous_utility (i : I) : Continuous fun x => utility A x i := by
  unfold utility
  exact continuous_finsetSum _ fun c _ => continuous_apply c

/-- A point records a lottery and any lower bound on all the approval probabilities. -/
abbrev Choice (C : Type) := (C → ℝ) × ℝ

def domain (d : ℝ) : Set (Choice C) :=
  {x | x.1 ∈ lot C ∧ d ≤ x.2 ∧ ∀ i, x.2 ≤ utility A x.1 i}

omit [Fintype I] in
theorem domain_convex (d : ℝ) : Convex ℝ (domain A d) := by
  intro x hx y hy a b ha hb h
  refine ⟨convex_lot C hx.1 hy.1 ha hb h, ?_, fun i => ?_⟩
  · change d ≤ a*x.2 + b*y.2
    calc
      d = a*d + b*d := by rw [← add_mul, h, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha)
        (mul_le_mul_of_nonneg_left hy.2.1 hb)
  · change a*x.2 + b*y.2 ≤ utility A (a • x.1 + b • y.1) i
    rw [utility_mix]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.2.2 i) ha)
      (mul_le_mul_of_nonneg_left (hy.2.2 i) hb)

omit [Fintype I] in
theorem domain_compact [Nonempty I] (d : ℝ) : IsCompact (domain A d) := by
  have he : domain A d = (Prod.fst ⁻¹' (lot C)) ∩
      ({x : Choice C | d ≤ x.2} ∩ ⋂ i, {x : Choice C | x.2 ≤ utility A x.1 i}) := by
    ext x
    simp [domain]
  refine IsCompact.of_isClosed_subset ((compact_lot C).prod (isCompact_Icc (a := d) (b := 1))) ?_ ?_
  · rw [he]
    exact ((compact_lot C).isClosed.preimage continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter (isClosed_iInter fun i =>
        isClosed_le continuous_snd ((continuous_utility A i).comp continuous_fst)))
  · intro x hx
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨hx.1, hx.2.1, (hx.2.2 i).trans (utility_le_one A hx.1 i)⟩

omit [Fintype I] in
theorem domain_positive [Nonempty I] (ha : ∀ i, (A i).Nonempty) :
    ∃ d : ℝ, 0 < d ∧ (domain A (4*d)).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨c, _⟩ := ha i
  have : Nonempty C := ⟨c⟩
  have hp : 0 < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos
  let r : ℝ := (Fintype.card C : ℝ)⁻¹
  have hr : 0 < r := inv_pos.mpr hp
  let y : C → ℝ := fun _ => r
  have hy : y ∈ lot C := by
    refine ⟨fun _ => hr.le, ?_⟩
    simp only [y, sum_const, card_univ, nsmul_eq_mul, r, mul_inv_cancel₀ hp.ne']
  refine ⟨r/4, by positivity, (y,r), hy, show 4*(r/4) ≤ r by linarith, ?_⟩
  intro j
  obtain ⟨u, hu⟩ := ha j
  exact single_le_sum (f := y) (fun _ _ => hr.le) hu

end
end ApprovalBound
