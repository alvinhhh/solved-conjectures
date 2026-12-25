import ArrivalCopy

/-! Sum just the edges within individual copies. Each original vertex has
one unit of capacity in each copy on either side. -/
namespace Arrivals
open Finset
open scoped Classical
variable {n d : ℕ} {g : Net (Fin n)} {x : Weights (Site n d)}

def core (x : Weights (Site n d)) : Weights (Fin n) :=
  fun i j => ∑ a, x (.inr (i,a)) (.inr (j,a))

private theorem keep (hx : Legal (board d g) x) (i j : Fin n) (a : Pair d) :
    (∑ b, x (.inr (i,a)) (.inr (j,b))) = x (.inr (i,a)) (.inr (j,a)) := by
  refine sum_eq_single a ?_ (by simp)
  intro b _ ne
  exact hx.supp _ _ fun e => ne e.1.symm

private theorem real_row (hx : Legal (board d g) x) (i : Fin n) (a : Pair d) :
    (∑ v, x (.inr (i,a)) (.inr v)) = ∑ j, x (.inr (i,a)) (.inr (j,a)) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => keep hx i j a

theorem core_row (hx : Legal (board d g) x) (i : Fin n) :
    (∑ j, core x i j) ≤ (d:ℝ)*d := by
  unfold core
  rw [sum_comm]
  calc
    _ ≤ ∑ _a : Pair d, (1:ℝ) := by
      refine sum_le_sum fun a _ => ?_
      rw [← real_row hx]
      have h := hx.row (.inr (i,a))
      rw [Fintype.sum_sum_type] at h
      exact (le_add_of_nonneg_left (sum_nonneg fun _ _ => hx.pos _ _)).trans h
    _ = _ := by simp [Pair]

theorem core_col (hx : Legal (board d g) x) (j : Fin n) :
    (∑ i, core x i j) ≤ (d:ℝ)*d := by
  unfold core
  rw [sum_comm]
  calc
    _ ≤ ∑ _a : Pair d, (1:ℝ) := by
      refine sum_le_sum fun a _ => ?_
      have h := hx.col (.inr (j,a))
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h
      refine le_trans ?_ ((le_add_of_nonneg_left (sum_nonneg fun _ _ => hx.pos _ _)).trans h)
      exact sum_le_sum fun i _ => single_le_sum (f := fun b => x (.inr (i,b)) (.inr (j,a)))
        (fun _ _ => hx.pos _ _) (mem_univ a)
    _ = _ := by simp [Pair]

theorem core_mass (hx : Legal (board d g) x) :
    (∑ u, ∑ v, x (.inr u) (.inr v)) = mass (core x) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [real_row hx, core]
  rw [sum_comm]

theorem core_loss (hx : Legal (board d g) x) :
    mass x ≤ mass (core x) + 2 * Fintype.card (Other n d) := by
  have h1 : (∑ u : Other n d, ∑ v, x (.inl u) v) ≤ Fintype.card (Other n d) := by
    simpa using sum_le_sum (s := univ) fun u _ => hx.row (.inl u)
  have h2 : (∑ u, ∑ v, x (.inr u) (.inl v)) ≤ Fintype.card (Other n d) := by
    rw [sum_comm]
    have aux (v : Other n d) : (∑ u, x (.inr u) (.inl v)) ≤ 1 := by
      have h := hx.col (.inl v)
      rw [Fintype.sum_sum_type] at h
      exact (le_add_of_nonneg_left (sum_nonneg fun _ _ => hx.pos _ _)).trans h
    simpa using sum_le_sum (s := univ) fun v _ => aux v
  unfold mass at *
  rw [Fintype.sum_sum_type]
  conv_lhs =>
    arg 2
    arg 2
    ext u
    rw [Fintype.sum_sum_type]
  rw [sum_add_distrib, core_mass hx]
  unfold mass
  linarith

end Arrivals

#print axioms Arrivals.core
#print axioms Arrivals.core_row
#print axioms Arrivals.core_col
#print axioms Arrivals.core_mass
#print axioms Arrivals.core_loss
