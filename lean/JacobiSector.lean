import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace JacobiRegion
open MeasureTheory Set Matrix
open scoped ENNReal

/-- The rising product beginning at a+1. -/
def rising (a : ℝ) (n : ℕ) : ℝ := ∏ i : Fin n, (a + 1 + (i.val : ℝ))

theorem rising_pos {a : ℝ} (ha : -1 < a) (n : ℕ) : 0 < rising a n := by
  exact Finset.prod_pos fun i _ => add_pos_of_pos_of_nonneg (by linarith) (Nat.cast_nonneg _)

/-- The nonnegative part of the body. Test the bound at any largest coordinate. -/
def sector (ι : Type) [Fintype ι] (a u : ℝ) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ i, (∀ j, x j ≤ x i) → (∑ j, x j) + a * x i ≤ u}

variable {n : ℕ} {a u : ℝ}

private def triangular (a : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then a+1+(i.val:ℝ) else if i < j then 1 else 0

private lemma triangular_det (a : ℝ) (n : ℕ) :
    (triangular a n).det = rising a n := by
  have ht : (triangular a n).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [triangular, h.ne', not_lt_of_ge h.le]
  rw [Matrix.det_of_isUpperTriangular ht]
  simp [triangular, rising]

private lemma adjacent (a : ℝ) (i : Fin n) (y : Fin (n+1) → ℝ) :
    ((triangular a (n+1)).mulVec y) i.castSucc - ((triangular a (n+1)).mulVec y) i.succ =
    (a+1+(i.val:ℝ)) * (y i.castSucc - y i.succ) := by
  have step (j : Fin (n+1)) :
      triangular a (n+1) i.castSucc j * y j - triangular a (n+1) i.succ j * y j =
      (if j = i.castSucc then (a+1+(i.val:ℝ))*y i.castSucc else 0) -
      (if j = i.succ then (a+1+(i.val:ℝ))*y i.succ else 0) := by
    rcases lt_trichotomy j i.castSucc with h|h|h
    · have h' : j < i.succ := h.trans (show i.castSucc < i.succ from Nat.lt_succ_self _)
      simp [triangular,h.ne,h'.ne,h.ne',h'.ne',not_lt_of_ge h.le,not_lt_of_ge h'.le]
    · subst j
      have l : i.castSucc < i.succ := Nat.lt_succ_self _
      simp [triangular, l.ne, l.ne', not_lt_of_ge l.le]
    · rcases eq_or_lt_of_le (show i.succ ≤ j from h) with g|g
      · subst j
        simp [triangular,h.ne,h.ne',h]
        ring
      · simp [triangular,h.ne,h.ne',g.ne,g.ne',h,g]
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
  simp_rw [step]
  rw [Finset.sum_sub_distrib]
  simp [mul_sub]

private lemma order_iff (ha : -1 < a) (y : Fin (n+1) → ℝ) :
    Antitone ((triangular a (n+1)).mulVec y) ↔ Antitone y := by
  rw [Fin.antitone_iff_succ_le, Fin.antitone_iff_succ_le]
  apply forall_congr'
  intro i
  have hp : 0 < a+1+(i.val:ℝ) :=
    add_pos_of_pos_of_nonneg (by linarith) (Nat.cast_nonneg _)
  rw [← sub_nonneg, adjacent, mul_nonneg_iff_of_pos_left hp, sub_nonneg]

private lemma first_coord (a : ℝ) (y : Fin (n+1) → ℝ) :
    ((triangular a (n+1)).mulVec y) 0 = (∑ j, y j) + a * y 0 := by
  simp [Matrix.mulVec, dotProduct, triangular, Fin.sum_univ_succ, fun j : Fin n => (Fin.succ_ne_zero j).symm]
  ring

private lemma last_coord (a : ℝ) (y : Fin (n+1) → ℝ) :
    ((triangular a (n+1)).mulVec y) (Fin.last _) = (a+1+n) * y (Fin.last _) := by
  simp only [Matrix.mulVec, dotProduct, triangular, Matrix.of_apply]
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj, not_lt_of_ge (Fin.le_last j)]
  · simp

private def chamber (n : ℕ) : Set (Fin n → ℝ) := {y | Antitone y}

private def box (n : ℕ) (u : ℝ) : Set (Fin n → ℝ) := Icc 0 (fun _ => u)

private lemma chamber_ineq (ha : -1 < a) (u : ℝ) (n : ℕ) :
    (triangular a n).toLin' ⁻¹' (box n u ∩ chamber n) =
      sector (Fin n) a u ∩ chamber n := by
  ext y
  cases n with
  | zero =>
    simp [box, chamber, sector, Antitone]
  | succ n =>
    let z := (triangular a (n+1)).mulVec y
    have ho : Antitone z ↔ Antitone y := order_iff ha y
    have hp : 0 < a+1+(n:ℝ) := add_pos_of_pos_of_nonneg (by linarith) (Nat.cast_nonneg n)
    have he : z 0 = (∑ j, y j) + a * y 0 := first_coord _ _
    have hl : z (Fin.last n) = (a+1+n) * y (Fin.last n) := last_coord _ _
    change ((0 ≤ z ∧ z ≤ fun _ => u) ∧ Antitone z) ↔ (y ∈ sector _ a u ∧ Antitone y)
    constructor
    · rintro ⟨⟨h₁,h₂⟩,hz⟩
      have hy := ho.mp hz
      refine ⟨⟨fun i => ?_, fun i hi => ?_⟩,hy⟩
      · have h : 0 ≤ z (Fin.last n) := h₁ _
        rw [hl,mul_nonneg_iff_of_pos_left hp] at h
        exact h.trans (hy (Fin.le_last i))
      · rw [le_antisymm (hy (Fin.zero_le i)) (hi 0), ← he]
        exact h₂ 0
    · rintro ⟨⟨h₁,h₂⟩,hy⟩
      have hz := ho.mpr hy
      refine ⟨⟨fun i => ?_, fun i => ?_⟩,hz⟩
      · exact (show 0 ≤ z (Fin.last n) by rw [hl]; exact mul_nonneg hp.le (h₁ _)).trans
          (hz (Fin.le_last i))
      · exact (hz (Fin.zero_le i)).trans (he.le.trans (h₂ 0 fun j => hy (Fin.zero_le j)))

private lemma closed_chamber (n : ℕ) : IsClosed (chamber n) := by
  have he : chamber n = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {x | x j ≤ x i} := by
    ext x
    simp only [chamber, mem_ofPred_eq, mem_iInter, Antitone]
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply j) (continuous_apply i)

private lemma vol_part (ha : -1 < a) (u : ℝ) (n : ℕ) :
    volume (sector (Fin n) a u ∩ chamber n) =
      ENNReal.ofReal (rising a n)⁻¹ * volume (box n u ∩ chamber n) := by
  rw [← chamber_ineq ha]
  have hm : MeasurableSet (box n u ∩ chamber n) :=
    measurableSet_Icc.inter (closed_chamber n).measurableSet
  have hd := triangular_det a n
  have hp := rising_pos ha n
  rw [← Measure.map_apply ((triangular a n).toLin'.continuous_of_finiteDimensional.measurable) hm,
    Real.map_matrix_volume_pi_eq_smul_volume_pi (show (triangular a n).det ≠ 0 by rw [hd]; exact hp.ne'),
    Measure.smul_apply, smul_eq_mul, hd, abs_of_pos (inv_pos.mpr hp)]

private theorem tie_zero {i j : Fin n} (hij : i ≠ j) :
    volume {x : Fin n → ℝ | x i = x j} = 0 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj j : (Fin n → ℝ) →ₗ[ℝ] ℝ)
  have he : {x : Fin n → ℝ | x i = x j} = (LinearMap.ker L : Set (Fin n → ℝ)) := by
    ext
    simp [L, sub_eq_zero]
  rw [he]
  apply Measure.addHaar_submodule
  intro h
  have hh : (fun k : Fin n => if k = i then (1:ℝ) else 0) ∈ LinearMap.ker L := by
    rw [h]
    exact Submodule.mem_top
  simp [L, Ne.symm hij] at hh

private lemma permute {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    MeasurePreserving (fun x : κ → ℝ => x ∘ e) := by
  exact volume_preserving_arrowCongr' e.symm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _)

private lemma remove_order (S : Set (Fin n → ℝ))
    (hS : ∀ (x : Fin n → ℝ) (e : Equiv.Perm (Fin n)), x ∘ e ∈ S ↔ x ∈ S)
    (hM : MeasurableSet (S ∩ chamber n)) :
    MeasurableSet S ∧ volume S = ∑ _p : Equiv.Perm (Fin n), volume (S ∩ chamber n) := by
  classical
  let E := fun p : Equiv.Perm (Fin n) => (fun x : Fin n → ℝ => x ∘ p) ⁻¹' (S ∩ chamber n)
  have hE (p : Equiv.Perm (Fin n)) : MeasurableSet (E p) := (permute p).measurable hM
  have hc : S = ⋃ p, E p := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      let p := Tuple.sort (fun i => -x i)
      refine ⟨p, (hS x p).mpr hx, ?_⟩
      intro i j hij
      exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -x i) hij)
    · rintro ⟨p,h⟩
      exact (hS x p).mp h.1
  have hd : Pairwise (fun i j => AEDisjoint volume (E i) (E j)) := by
    intro p q hpq
    obtain ⟨i,hi⟩ : ∃ i, p i ≠ q i := by
      by_contra! h
      exact hpq (Equiv.ext h)
    refine measure_mono_null (fun x hx => ?_) (tie_zero hi)
    exact congrFun (Tuple.unique_antitone (f := x) (σ := p) (τ := q) hx.1.2 hx.2.2) i
  refine ⟨by rw [hc]; exact MeasurableSet.iUnion hE, ?_⟩
  calc
    volume S = volume (⋃ p, E p) := congrArg volume hc
    _ = ∑' p, volume (E p) := measure_iUnion₀ hd (fun p => (hE p).nullMeasurableSet)
    _ = ∑ _p : Equiv.Perm (Fin n), volume (S ∩ chamber n) := by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro p _
      exact (permute p).measure_preimage hM.nullMeasurableSet

private theorem sector_equiv {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x : κ → ℝ) (a u : ℝ) :
    x ∘ e ∈ sector ι a u ↔ x ∈ sector κ a u := by
  simp only [sector, mem_ofPred_eq, Function.comp_apply, Equiv.sum_comp e x]
  constructor
  · rintro ⟨hn,hm⟩
    refine ⟨e.surjective.forall.mpr hn, ?_⟩
    intro i hi
    obtain ⟨j,rfl⟩ := e.surjective i
    exact hm j fun k => hi (e k)
  · rintro ⟨hn,hm⟩
    exact ⟨fun i => hn (e i), fun i hi => hm (e i) (e.surjective.forall.mpr hi)⟩

private theorem sector_fin (ha : -1 < a) (u : ℝ) (n : ℕ) :
    MeasurableSet (sector (Fin n) a u) ∧
    volume (sector (Fin n) a u) = ENNReal.ofReal (rising a n)⁻¹ * ENNReal.ofReal u ^ n := by
  have hm : MeasurableSet (box n u ∩ chamber n) :=
    measurableSet_Icc.inter (closed_chamber n).measurableSet
  have hq : ∀ (x : Fin n → ℝ) (e : Equiv.Perm (Fin n)), x ∘ e ∈ box n u ↔ x ∈ box n u := by
    intro x e
    simp only [box,mem_Icc,Pi.le_def,Pi.zero_apply,Function.comp_apply]
    exact and_congr (e.surjective.forall (p := fun i => 0 ≤ x i)).symm
      (e.surjective.forall (p := fun i => x i ≤ u)).symm
  have hc : MeasurableSet (sector (Fin n) a u ∩ chamber n) := by
    rw [← chamber_ineq ha]
    exact hm.preimage (triangular a n).toLin'.continuous_of_finiteDimensional.measurable
  obtain ⟨h1,h2⟩ := remove_order _ (fun x e => sector_equiv e x a u) hc
  refine ⟨h1, ?_⟩
  rw [h2]
  simp_rw [vol_part ha u n]
  rw [← Finset.mul_sum, ← (remove_order _ hq hm).2]
  simp [box, Real.volume_Icc_pi]

/-- Lebesgue volume of one nonnegative factor, including the empty set of indices. -/
theorem sector_volume (ι : Type) [Fintype ι] (ha : -1 < a) (u : ℝ) :
    MeasurableSet (sector ι a u) ∧
    volume (sector ι a u) = ENNReal.ofReal (rising a (Fintype.card ι))⁻¹ *
      ENNReal.ofReal u ^ Fintype.card ι := by
  let e := (Fintype.equivFin ι).symm
  have h : sector ι a u = (fun x => x ∘ e) ⁻¹' sector _ a u :=
    Set.ext fun x => (sector_equiv e x a u).symm
  obtain ⟨hm,hv⟩ := sector_fin ha u (Fintype.card ι)
  rw [h]
  exact ⟨(permute e).measurable hm, ((permute e).measure_preimage hm.nullMeasurableSet).trans hv⟩

end JacobiRegion

#print axioms JacobiRegion.rising
#print axioms JacobiRegion.rising_pos
#print axioms JacobiRegion.sector
#print axioms JacobiRegion.sector_volume
