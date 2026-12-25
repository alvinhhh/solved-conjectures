import JacobiSector
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace JacobiRegion
open MeasureTheory Set
open scoped ENNReal

/-- The positive and negative parts have separate sum-plus-maximum constraints. -/
def region (n : ℕ) (a b u v : ℝ) : Set (Fin n → ℝ) :=
  {x | (fun i => max (-x i) 0) ∈ sector (Fin n) a v ∧
       (fun i => max (x i) 0) ∈ sector (Fin n) b u}

variable {n : ℕ} {a b u v : ℝ}

private lemma sector_support (P : Fin n → Prop) [DecidablePred P] (y : Fin n → ℝ)
    (hy : ∀ i, 0 ≤ y i) (h0 : ∀ i, ¬P i → y i = 0) (a : ℝ) (hu : 0 ≤ u) :
    y ∈ sector (Fin n) a u ↔ (fun i : Subtype P => y i) ∈ sector (Subtype P) a u := by
  have hs : (∑ i, y i) = ∑ i : Subtype P, y i := by
    rw [← Fintype.sum_subtype_add_sum_subtype P y]
    have h : (∑ i : {i // ¬ P i}, y i) = 0 := Finset.sum_eq_zero fun i _ => h0 i i.property
    rw [h, add_zero]
  constructor
  · intro h
    refine ⟨fun i => hy i, ?_⟩
    intro i hi
    change (∑ j : Subtype P, y j) + a * y i ≤ u
    rw [← hs]
    refine h.2 i (fun j => ?_)
    by_cases hj : P j
    · exact hi ⟨j,hj⟩
    · rw [h0 j hj]
      exact hy i
  · intro h
    refine ⟨hy, ?_⟩
    intro i hi
    by_cases hip : P i
    · rw [hs]
      exact h.2 ⟨i,hip⟩ fun j => hi j
    · have hy0 (j : Fin n) : y j = 0 := le_antisymm ((hi j).trans (h0 i hip).le) (hy j)
      simp [hy0, hu]

private def orthant (s : Finset (Fin n)) (a b u v : ℝ) : Set (Fin n → ℝ) :=
  {x | (fun i : {j // j ∈ s} => -x i) ∈
         @sector {j // j ∈ s} (Subtype.fintype (fun j => j ∈ s)) a v ∧
       (fun i : {j // j ∉ s} => x i) ∈ sector _ b u}

private lemma signed_mem {s : Finset (Fin n)} {x : Fin n → ℝ}
    (hn : ∀ i ∈ s, x i ≤ 0) (hp : ∀ i ∉ s, 0 ≤ x i) (a b : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    x ∈ region n a b u v ↔ x ∈ orthant s a b u v := by
  have en : (fun i : {j // j ∈ s} => max (-x i) 0) = (fun i : {j // j ∈ s} => -x i) :=
    funext fun i => max_eq_left (neg_nonneg.mpr (hn i i.property))
  have ep : (fun i : {j // j ∉ s} => max (x i) 0) = (fun i : {j // j ∉ s} => x i) :=
    funext fun i => max_eq_left (hp i i.property)
  simp only [region, orthant, mem_ofPred_eq]
  rw [sector_support (fun i => i ∈ s) (fun i => max (-x i) 0) (fun i => le_max_right _ _)
      (fun i h => max_eq_right (neg_nonpos.mpr (hp i h))) a hv,
    sector_support (fun i => i ∉ s) (fun i => max (x i) 0) (fun i => le_max_right _ _)
      (fun i h => max_eq_right (hn i (not_not.mp h))) b hu, en, ep]

private lemma cover (n : ℕ) (a b : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    region n a b u v = ⋃ s : Finset (Fin n), orthant s a b u v := by
  ext x
  rw [mem_iUnion]
  constructor
  · intro h
    let s := Finset.univ.filter (fun i => x i ≤ 0)
    have hs (i : Fin n) : i ∈ s ↔ x i ≤ 0 := by simp [s]
    exact ⟨s, (signed_mem (fun i hi => (hs i).mp hi)
      (fun i hi => (not_le.mp (mt (hs i).mpr hi)).le) a b hu hv).mp h⟩
  · rintro ⟨s,h⟩
    exact (signed_mem (s := s) (fun i hi => neg_nonneg.mp (h.1.1 ⟨i,hi⟩))
      (fun i hi => h.2.1 ⟨i,hi⟩) a b hu hv).mpr h

private lemma axis_null (i : Fin n) : volume {x : Fin n → ℝ | x i = 0} = 0 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  change volume (LinearMap.ker L : Set (Fin n → ℝ)) = 0
  apply Measure.addHaar_submodule
  intro h
  have hh : (fun _ : Fin n => (1:ℝ)) ∈ LinearMap.ker L := by
    rw [h]
    exact Submodule.mem_top
  simp [L] at hh

private lemma orthant_disjoint (n : ℕ) (a b u v : ℝ) :
    Pairwise (fun s t : Finset (Fin n) => AEDisjoint volume
      (orthant s a b u v) (orthant t a b u v)) := by
  have hab {s t : Finset (Fin n)} (i : Fin n) (hs : i ∈ s) (ht : i ∉ t) :
      AEDisjoint volume (orthant s a b u v) (orthant t a b u v) := by
    exact measure_mono_null (fun x hx =>
      le_antisymm (neg_nonneg.mp (hx.1.1.1 ⟨i,hs⟩)) (hx.2.2.1 ⟨i,ht⟩)) (axis_null i)
  intro s t h
  by_cases hst : s ⊆ t
  · obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp (mt (Finset.Subset.antisymm hst) h)
    exact (hab i hi hj).symm
  · obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp hst
    exact hab i hi hj

private def factor (a u : ℝ) (m : ℕ) : ℝ≥0∞ := ENNReal.ofReal (rising a m)⁻¹ *
  ENNReal.ofReal u ^ m

private lemma signed_volume (P : Fin n → Prop) [DecidablePred P]
    (ha : -1 < a) (hb : -1 < b) (u v : ℝ) :
    let D := {x : Fin n → ℝ | (fun i : Subtype P => -x i) ∈ sector _ a v ∧
      (fun i : {i // ¬P i} => x i) ∈ sector _ b u}
    MeasurableSet D ∧ volume D = factor a v (Fintype.card (Subtype P)) *
      factor b u (n - Fintype.card (Subtype P)) := by
  dsimp only
  let A := sector (Subtype P) a v
  let B := sector {i // ¬P i} b u
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) P
  have he : MeasurePreserving e :=
    volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n => ℝ) P
  have hn : MeasurePreserving (fun x : (Subtype P) → ℝ => -x) :=
    Measure.measurePreserving_neg (volume : Measure (Subtype P → ℝ))
  have hS : {x : Fin n → ℝ | (fun i : Subtype P => -x i) ∈ sector _ a v ∧
      (fun i : {i // ¬P i} => x i) ∈ sector _ b u} = e ⁻¹' ((Neg.neg ⁻¹' A) ×ˢ B) := by rfl
  obtain ⟨hm,hv⟩ := sector_volume (Subtype P) ha v
  obtain ⟨hx,hu⟩ := sector_volume {i // ¬P i} hb u
  have hme : MeasurableSet ((Neg.neg ⁻¹' A) ×ˢ B) := (hn.measurable hm).prod hx
  rw [hS]
  refine ⟨he.measurable hme, ?_⟩
  rw [he.measure_preimage hme.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod]
  unfold A B
  rw [hn.measure_preimage hm.nullMeasurableSet]
  rw [hv,hu]
  simp only [Fintype.card_subtype_compl, Fintype.card_fin, factor]


private lemma orthant_volume (s : Finset (Fin n)) (ha : -1 < a) (hb : -1 < b) (u v : ℝ) :
    MeasurableSet (orthant s a b u v) ∧
    volume (orthant s a b u v) = factor a v s.card * factor b u (n-s.card) := by
  have h := signed_volume (fun i => i ∈ s) ha hb u v
  have hh : @Fintype.card {i // i ∈ s} (Subtype.fintype (fun i => i ∈ s)) = s.card := by
    rw [Fintype.card_subtype]
    simp
  rw [hh] at h
  exact h


private lemma all_cards (n : ℕ) (g : ℕ → ℝ) :
    (∑ s : Finset (Fin n), g s.card) =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * g k := by
  rw [← Finset.powerset_univ, Finset.sum_powerset]
  simp only [Finset.sum_powersetCard, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]

private lemma factor_finite (a u : ℝ) (m : ℕ) : factor a u m ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

private lemma factor_real (ha : -1 < a) (hu : 0 ≤ u) (m : ℕ) :
    (factor a u m).toReal = u^m / rising a m := by
  rw [factor, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hu,
      ENNReal.toReal_ofReal (inv_pos.mpr (rising_pos ha m)).le, div_eq_mul_inv, mul_comm]

/-- Split the volume by the number of negative coordinates. -/
theorem volume_region (n : ℕ) (ha : -1 < a) (hb : -1 < b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    volume.real (region n a b u v) =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) *
        ((v^k / rising a k) * (u^(n-k) / rising b (n-k))) := by
  rw [measureReal_def, cover n a b hu hv,
    measure_iUnion₀ (orthant_disjoint n a b u v)
      (fun s => (orthant_volume s ha hb u v).1.nullMeasurableSet), tsum_fintype]
  have hm (s : Finset (Fin n)) := (orthant_volume s ha hb u v).2
  simp_rw [hm]
  rw [ENNReal.toReal_sum (fun s _ => ENNReal.mul_ne_top
    (factor_finite _ _ _) (factor_finite _ _ _))]
  simp only [ENNReal.toReal_mul, factor_real ha hv, factor_real hb hu]
  exact all_cards n (fun k => (v^k / rising a k) * (u^(n-k) / rising b (n-k)))

end JacobiRegion

#print axioms JacobiRegion.region
#print axioms JacobiRegion.volume_region
