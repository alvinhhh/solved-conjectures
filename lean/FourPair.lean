import FourBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Comparing the pair sums on a cube and its translate

Summing over all masks makes the cube sum invariant under each mask translation.
Consequently a correlation of two such sums is the number of masks times the
correlation obtained by expanding only the second sum.
-/

noncomputable section
namespace FourPerm

variable {d : ℕ}

private theorem translate_sum {G : Type} [Fintype G] [AddCommGroup G]
    (f : G → ℝ) (a : G) : (∑ x, f (x + a)) = ∑ x, f x := by
  let e : G ≃ G := ⟨fun x => x + a, fun y => y - a,
    fun x => add_sub_cancel_right x a, fun y => sub_add_cancel y a⟩
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem bit_frag (v : V) (a b : Fin 2) :
    (if a + b = 0 then (0 : V) else v) =
      (if a = 0 then (0 : V) else v) + (if b = 0 then (0 : V) else v) := by
  revert v a b
  decide

private theorem frag_add (h : Dir d) (s t : Mask d) :
    frag h (s+t) = frag h s + frag h t := by
  funext i
  exact bit_frag (h i).val (s i) (t i)

private def cube (f : X d → ℝ) (h : Dir d) (x : X d) : ℝ :=
  ∑ t : Mask d, f (x + frag h t)

private theorem cube_shift (f : X d → ℝ) (h : Dir d) (x : X d) (s : Mask d) :
    cube f h (x + frag h s) = cube f h x := by
  unfold cube
  refine Eq.trans ?_ (translate_sum (fun t => f (x + frag h t)) s)
  apply Finset.sum_congr rfl
  intro t _
  rw [frag_add, add_assoc, add_comm (frag h s)]

private theorem cube_correlation (f : X d → ℝ) (h : Dir d) (a : X d) :
    (∑ x, cube f h x * cube f h (x + a)) =
    (Fintype.card (Mask d) : ℝ) * ∑ x, f x * cube f h (x + a) := by
  calc
    _ = ∑ s : Mask d, ∑ x, f (x + frag h s) * cube f h (x + a) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_mul _ _ _
    _ = ∑ _s : Mask d, ∑ x, f x * cube f h (x + a) := by
      apply Finset.sum_congr rfl
      intro s _
      refine Eq.trans ?_ (translate_sum (fun x => f x * cube f h (x + a)) (frag h s))
      apply Finset.sum_congr rfl
      intro x _
      rw [add_right_comm x (frag h s) a, cube_shift]
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem correlation_le (g : X d → ℝ) (a : X d) :
    (∑ x, g x * g (x + a)) ≤ ∑ x, g x * g x := by
  have h : (∑ x, 2 * (g x * g (x + a))) ≤
      ∑ x, (g x * g x + g (x+a) * g (x+a)) := by
    apply Finset.sum_le_sum
    intro x _
    nlinarith [sq_nonneg (g x - g (x+a))]
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    translate_sum (fun x => g x * g x) a] at h
  linarith

theorem pair_bound (A : X d → ℝ) (h : Dir d) :
    (∑ x : X d, ∑ t : Mask d, pair A h x * pair A h (x + rot h + frag h t)) ≤
    ∑ x : X d, ∑ t : Mask d, pair A h x * pair A h (x + frag h t) := by
  have hc := correlation_le (cube (pair A h) h) (rot h)
  have he := cube_correlation (pair A h) h 0
  simp only [add_zero] at he
  rw [cube_correlation, he] at hc
  have hp : (0 : ℝ) < Fintype.card (Mask d) := by
    exact_mod_cast Fintype.card_pos
  simp only [← Finset.mul_sum]
  exact le_of_mul_le_mul_left hc hp

private def turnHom : V →+ V where
  toFun := turn
  map_zero' := by decide
  map_add' := by decide

private theorem rot_sum_zero (h : Dir d) (hv : ∑ i, vec h i = 0) :
    ∑ i, rot h i = 0 := by
  change ∑ i, turnHom (vec h i) = 0
  rw [← map_sum, hv, map_zero]

private theorem latin_shift (x a : X d) (ha : ∑ i, a i = 0) :
    latin (x + a) = latin x := by
  simp only [latin, Pi.add_apply, Finset.sum_add_distrib, ha, add_zero]

private theorem latin_pair_shift (h : Dir d) (x : X d) :
    pair latin h (x + rot h) = pair latin h x := by
  by_cases hv : ∑ i, vec h i = 0
  · have hr := rot_sum_zero h hv
    unfold pair
    rw [latin_shift x _ hr, add_right_comm x (rot h) (vec h), latin_shift _ _ hr]
  · have hz (y : X d) : pair latin h y = 0 := by
      by_cases hy : ∑ i, y i = 0
      · simp [pair, latin, Pi.add_apply, Finset.sum_add_distrib, hy, hv]
      · simp [pair, latin, hy]
    rw [hz, hz]

theorem pair_eq (h : Dir d) :
    (∑ x : X d, ∑ t : Mask d, pair latin h x * pair latin h (x + rot h + frag h t)) =
    ∑ x : X d, ∑ t : Mask d, pair latin h x * pair latin h (x + frag h t) := by
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro t _
  rw [add_right_comm x (rot h) (frag h t), latin_pair_shift]

end FourPerm

#print axioms FourPerm.pair_bound
#print axioms FourPerm.pair_eq
