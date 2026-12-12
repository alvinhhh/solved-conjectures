import SSIScore
import SSIDiff
import SSIArea

noncomputable section
namespace SSI
open Finset Polynomial

variable {α : Type} [DecidableEq α] [Fintype α]

theorem avg_zero (f : Game α) : avg (fun _ => 0) f = f ∅ := by
  unfold avg
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp [mass]
  · intro S _ hS
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hS
    have hm : mass univ (fun _ : α => (0 : ℝ)) S = 0 :=
      prod_eq_zero (mem_univ i) (by simp [hi])
    rw [hm, zero_mul]

theorem avg_univ (f : Game α) : avg (fun _ => 1) f = f univ := by
  unfold avg
  rw [sum_eq_single_of_mem univ (mem_powerset.mpr (subset_univ _))]
  · simp [mass]
  · intro S _ hS
    have hex : ∃ i, i ∉ S := by
      by_contra h
      exact hS (eq_univ_of_forall fun i => by
        by_contra hi
        exact h ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := hex
    have hm : mass univ (fun _ : α => (1 : ℝ)) S = 0 :=
      prod_eq_zero (mem_univ i) (by simp [hi])
    rw [hm, zero_mul]

private def line (a : α → ℝ) (i : α) : ℝ[X] := X + C (a i)

/-- The Bernoulli average on the line with coordinates p + aᵢ. -/
def path (a : α → ℝ) (f : Game α) : ℝ[X] :=
  ∑ S ∈ univ.powerset, mass univ (line a) S * C (f S)

theorem eval_path (p : ℝ) (a : α → ℝ) (f : Game α) :
    (path a f).eval p = avg (fun i => p + a i) f := by
  unfold path avg
  rw [eval_finsetSum]
  refine sum_congr rfl fun S _ => ?_
  rw [eval_mul, eval_C]
  congr 1
  unfold mass
  rw [eval_prod]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [hi, line]

theorem path_add (a : α → ℝ) (f g : Game α) :
    path a (f+g) = path a f + path a g := by
  simp only [path, Pi.add_apply, map_add, mul_add, sum_add_distrib]

theorem path_sub (a : α → ℝ) (f g : Game α) :
    path a (f-g) = path a f - path a g := by
  simp only [path, Pi.sub_apply, map_sub, mul_sub, sum_sub_distrib]

theorem path_smul (a : α → ℝ) (c : ℝ) (f : Game α) :
    path a (c • f) = c • path a f := by
  simp only [path, Pi.smul_apply, smul_eq_mul, map_mul, smul_eq_C_mul, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem path_sum {β : Type} (a : α → ℝ) (B : Finset β) (f : β → Game α) :
    path a (∑ j ∈ B, f j) = ∑ j ∈ B, path a (f j) := by
  simp only [path, Finset.sum_apply, map_sum, mul_sum]
  rw [sum_comm]

private theorem path_diff (a : α → ℝ) (f : Game α) (i : α) :
    path a (diff i f) = ∑ S ∈ (univ.erase i).powerset,
      mass (univ.erase i) (line a) S * C (f (insert i S) - f S) := by
  have h := mass_pair (line a) (notMem_erase i univ) (fun S => C (diff i f S))
  rw [insert_erase (mem_univ i)] at h
  rw [path, h]
  refine sum_congr rfl fun S hS => ?_
  have hi : i ∉ S := fun h' => notMem_erase i univ (mem_powerset.mp hS h')
  simp only [diff, erase_insert hi, erase_eq_of_notMem hi, insert_idem]
  ring

private theorem split_coord (i : α) (F : Finset α → ℝ[X]) :
    (∑ S ∈ univ.powerset, F S) = ∑ S ∈ (univ.erase i).powerset,
      (F S + F (insert i S)) := by
  rw [← insert_erase (mem_univ i), sum_powerset_insert (notMem_erase i univ),
    sum_add_distrib, erase_insert (notMem_erase i univ)]

private theorem deriv_coord (a : α → ℝ) (f : Game α) (i : α) :
    (∑ S ∈ univ.powerset, mass (univ.erase i) (line a) S *
      derivative (if i ∈ S then line a i else 1-line a i) * C (f S)) =
    path a (diff i f) := by
  rw [split_coord i, path_diff]
  refine sum_congr rfl fun S hS => ?_
  have hi : i ∉ S := fun h => notMem_erase i univ (mem_powerset.mp hS h)
  rw [mass_ignore _ (notMem_erase i univ), ite_eq_right hi,
    ite_eq_left (mem_insert_self i S), map_sub, derivative_one, line, map_add,
    derivative_X, derivative_C, map_sub]
  ring

theorem deriv_path (a : α → ℝ) (f : Game α) :
    derivative (path a f) = path a (D univ f) := by
  rw [D, path_sum]
  conv_lhs =>
    unfold path mass
    simp only [map_sum, derivative_mul, derivative_C, mul_zero, add_zero,
      derivative_prod_finset, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => deriv_coord a f i

omit [Fintype α] in
private theorem mass_const (U S : Finset α) (h : S ⊆ U) :
    mass U (line (0 : α → ℝ)) S = X^S.card * (1-X)^(U.card-S.card) := by
  have hin : (∏ i ∈ S, if i ∈ S then line (0 : α → ℝ) i else 1-line 0 i) = X^S.card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by simp [hi, line]
  have hout : (∏ i ∈ U \ S, if i ∈ S then line (0 : α → ℝ) i else 1-line 0 i) =
      (1-X)^(U.card-S.card) := by
    rw [← card_sdiff_of_subset h, ← prod_const]
    exact prod_congr rfl fun i hi => by simp [(mem_sdiff.mp hi).2, line]
  unfold mass
  rw [← prod_sdiff h, hin, hout, mul_comm]

theorem area_phi (f : Game α) (i : α) :
    area 0 1 (path 0 (diff i f)) = phi f i := by
  rw [path_diff, map_sum, phi]
  refine sum_congr rfl fun S hS => ?_
  have h := mem_powerset.mp hS
  have hcard : S.card ≤ Fintype.card α - 1 := by
    simpa only [card_erase_of_mem (mem_univ i), card_univ] using card_le_card h
  have hn : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [mass_const _ _ h, card_erase_of_mem (mem_univ i), card_univ, mul_comm _ (C _),
    ← smul_eq_C_mul, map_smul, smul_eq_mul, area_beta, coeff,
    show S.card + (Fintype.card α - 1 - S.card) + 1 = Fintype.card α by omega,
    mul_comm]

end SSI

#print axioms SSI.avg_zero
#print axioms SSI.avg_univ
#print axioms SSI.eval_path
#print axioms SSI.path_add
#print axioms SSI.path_sub
#print axioms SSI.path_smul
#print axioms SSI.path_sum
#print axioms SSI.deriv_path
#print axioms SSI.area_phi
