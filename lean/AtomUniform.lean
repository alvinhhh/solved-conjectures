import AtomSharp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace LatticeAtom
open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {k : ℕ} {X Y : Ω → ℝ} {x : ℕ → ℝ}

def UnitUniform (μ : Measure Ω) (X : Ω → ℝ) : Prop :=
  Measurable X ∧ μ.map X = volume.restrict (Icc (0:ℝ) 1)

def GridSum (μ : Measure Ω) (X Y : Ω → ℝ) (k : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, μ.real {w | X w + Y w = ((t:ℝ)+1)/k} = x t / (k:ℝ)

private def cell (k : ℕ) (X : Ω → ℝ) (i : ℕ) :=
  X ⁻¹' Ioo ((i:ℝ)/k) (((i:ℝ)+1)/k)

omit [IsProbabilityMeasure μ] in
private lemma cell_measure (hk : 0 < (k:ℝ)) (hX : UnitUniform μ X) {i : ℕ} (hi : i < k) :
    μ.real (cell k X i) = 1/(k:ℝ) := by
  have sub : Ioo ((i:ℝ)/k) (((i:ℝ)+1)/k) ⊆ Icc (0:ℝ) 1 := by
    intro z hz
    have hb : (i:ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hi
    exact ⟨(div_nonneg (Nat.cast_nonneg i) hk.le).trans hz.1.le,
      hz.2.le.trans ((div_le_one hk).mpr hb)⟩
  rw [cell, ← map_measureReal_apply hX.1 measurableSet_Ioo, hX.2,
    measureReal_restrict_apply measurableSet_Ioo, inter_eq_left.mpr sub,
    Real.volume_real_Ioo_of_le (div_le_div_of_nonneg_right (by linarith) hk.le)]
  ring

omit [MeasurableSpace Ω] in
private lemma cell_disj (hk : 0 < (k:ℝ)) (X : Ω → ℝ) :
    (↑(Finset.range k) : Set ℕ).PairwiseDisjoint (cell k X) := by
  have h {i j : ℕ} (hij : i < j) : Disjoint (cell k X i) (cell k X j) := by
    apply Set.disjoint_left.mpr
    intro w hi hj
    have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
    exact (not_lt.mpr (div_le_div_of_nonneg_right hh hk.le)) (hj.1.trans hi.2)
  intro i _ j _ hij
  exact (lt_or_gt_of_ne hij).elim h (fun hh => (h hh).symm)

private lemma ae_union {A : ℕ → Set Ω} {n : ℕ}
    (hd : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint A)
    (hm : ∀ i, MeasurableSet (A i)) (hs : ∑ i ∈ Finset.range n, μ.real (A i) = 1) :
    ∀ᵐ w ∂μ, ∃ i ∈ Finset.range n, w ∈ A i := by
  have hU : MeasurableSet (⋃ i ∈ Finset.range n, A i) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hm i
  have h : ∀ᵐ w ∂μ, w ∈ ⋃ i ∈ Finset.range n, A i := by
    rw [ae_iff]
    change μ (⋃ i ∈ Finset.range n, A i)ᶜ = 0
    rw [← measureReal_eq_zero_iff, measureReal_compl hU, probReal_univ,
      measureReal_biUnion_finset hd (fun i _ => hm i), hs, sub_self]
  simpa only [mem_iUnion, exists_prop] using h

private lemma partition (hk : 0 < (k:ℝ)) (hX : UnitUniform μ X)
    {B : Set Ω} (hB : MeasurableSet B) :
    μ.real B = ∑ i ∈ Finset.range k, μ.real (B ∩ cell k X i) := by
  have hm (i : ℕ) : MeasurableSet (cell k X i) := hX.1 measurableSet_Ioo
  have hs : (∑ i ∈ Finset.range k, μ.real (cell k X i)) = 1 := by
    rw [Finset.sum_congr rfl (fun i hi => cell_measure hk hX (Finset.mem_range.mp hi))]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hd : (↑(Finset.range k) : Set ℕ).PairwiseDisjoint (fun i => B ∩ cell k X i) := by
    intro i hi j hj hij
    exact (cell_disj hk X hi hj hij).mono inter_subset_right inter_subset_right
  rw [← measureReal_biUnion_finset hd (fun i _ => hB.inter (hm i))]
  apply measureReal_congr
  filter_upwards [ae_union (cell_disj hk X) hm hs] with w hw
  apply propext
  simp only [mem_iUnion, exists_prop, mem_inter_iff]
  exact ⟨fun hb => ⟨hw.choose, hw.choose_spec.1, hb, hw.choose_spec.2⟩,
    fun ⟨_, _, hb, _⟩ => hb⟩

omit [MeasurableSpace Ω] in
private lemma index_eq (hk : 0 < (k:ℝ)) {i j t : ℕ} {w : Ω}
    (hi : w ∈ cell k X i) (hj : w ∈ cell k Y j)
    (ht : X w + Y w = ((t:ℝ)+1)/k) : i+j = t := by
  have hl := add_lt_add hi.1 hj.1
  have hu := add_lt_add hi.2 hj.2
  rw [ht, ← add_div, div_lt_div_iff_of_pos_right hk] at hl hu
  have h1 : i+j < t+1 := by exact_mod_cast hl
  have h2 : t+1 < i+1+(j+1) := by exact_mod_cast hu
  omega

/-- Cutting both continuous uniforms into equal cells gives an actual doubly stochastic
matrix whose anti-diagonal sums are the prescribed lattice counts. -/
theorem to_matrix (hk : 0 < k) {c : ℝ} (hx : Counts k c x)
    (hX : UnitUniform μ X) (hY : UnitUniform μ Y) (hS : GridSum μ X Y k x) :
    Realizable k x := by
  have hr : 0 < (k:ℝ) := by exact_mod_cast hk
  let S (t : ℕ) : Set Ω := {w | X w + Y w = ((t:ℝ)+1)/k}
  have hm (t : ℕ) : MeasurableSet (S t) :=
    (hX.1.add hY.1) (measurableSet_singleton (((t:ℝ)+1)/k))
  have hd : (↑(Finset.range (2*k-1)) : Set ℕ).PairwiseDisjoint S := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun w hi hj => hij ?_
    have h : ((i:ℝ)+1)/k = ((j:ℝ)+1)/k := Eq.trans (Eq.symm hi) hj
    exact Nat.cast_injective (add_right_cancel ((div_left_inj' hr.ne').mp h))
  have hs : (∑ t ∈ Finset.range (2*k-1), μ.real (S t)) = 1 := by
    have h1 := hx.2.2.1
    simp only [total, mul_one] at h1
    have hh (t : ℕ) : μ.real (S t) = x t / (k:ℝ) := hS t
    rw [Finset.sum_congr rfl (fun t _ => hh t)]
    rw [← Finset.sum_div, h1, div_self hr.ne']
  have hpart := ae_union hd hm hs
  have hmx (i : ℕ) : MeasurableSet (cell k X i) := hX.1 measurableSet_Ioo
  have hmy (j : ℕ) : MeasurableSet (cell k Y j) := hY.1 measurableSet_Ioo
  refine ⟨fun i j => (k:ℝ) * μ.real (cell k X i ∩ cell k Y j),
    fun _ _ _ _ => mul_nonneg hr.le measureReal_nonneg, ?_, ?_, ?_⟩
  · intro i hi
    rw [← Finset.mul_sum, ← partition hr hY (hmx i), cell_measure hr hX hi]
    field_simp
  · intro j hj
    simp_rw [inter_comm (cell k X _) (cell k Y j)]
    rw [← Finset.mul_sum, ← partition hr hX (hmy j), cell_measure hr hY hj]
    field_simp
  · intro t
    have he : x t = (k:ℝ) * μ.real (S t) := by
      have ht : μ.real (S t) = x t / (k:ℝ) := hS t
      rw [ht]
      field_simp
    rw [he, partition hr hX (hm t), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [partition hr hY ((hm t).inter (hmx i)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · next h =>
      congr 1
      apply measureReal_congr
      filter_upwards [hpart] with w hw
      apply propext
      refine ⟨fun hh => ⟨hh.1.2, hh.2⟩, fun hh => ⟨⟨?_,hh.1⟩,hh.2⟩⟩
      obtain ⟨s,_,hss⟩ := hw
      have hst : s = t := (index_eq hr hh.1 hh.2 hss).symm.trans h
      exact hst ▸ hss
    · next h =>
      have hem : S t ∩ cell k X i ∩ cell k Y j = ∅ :=
        eq_empty_of_forall_notMem fun _ hh => h (index_eq hr hh.1.2 hh.2 hh.1.1)
      rw [hem, measureReal_empty, mul_zero]

/-- A lattice law below every proposed enlarged cap which cannot be a sum of uniforms
on any probability space. For k ≥ 4 it passes both convex comparisons. -/
theorem sharp_uniform (hk : 3 ≤ k) {c : ℝ} (hc : 1 < c) :
    ∃ x : ℕ → ℝ, Counts k c x ∧ Ordinary k x ∧ (4 ≤ k → Folded k x) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X Y : Ω → ℝ), UnitUniform μ X → UnitUniform μ Y → ¬GridSum μ X Y k x := by
  obtain ⟨w,hw,ho,hf,hn⟩ := sharp hk hc
  exact ⟨w,hw,ho,hf,fun {_} _ _ _ _ _ hX hY hS =>
    hn (to_matrix (by omega) hw hX hY hS)⟩

end LatticeAtom

#print axioms LatticeAtom.UnitUniform
#print axioms LatticeAtom.GridSum
#print axioms LatticeAtom.to_matrix
#print axioms LatticeAtom.sharp_uniform
