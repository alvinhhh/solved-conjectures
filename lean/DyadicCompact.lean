import DyadicMoments
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace DyadicMeans

abbrev Box (m : ℕ) := Fin (m+1) → Set.Icc (0 : ℝ) 1

def clipped (R : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  (x i - (max t (2 * x i + R)⁻¹)⁻¹)^2

def small {m : ℕ} (R : ℝ) (u : Box m) (i : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => clipped R i (u j : ℝ))

def total {m : ℕ} (p : ℕ → ℝ) (R : ℝ) (u : Box m) : ℝ :=
  ∑' i, p i * small R u i

private theorem compact_x_nonneg (i : ℕ) : 0 ≤ x i := by
  unfold x
  positivity

private theorem compact_den_pos {R : ℝ} (hr : 0 < R) (i : ℕ) (t : ℝ) :
    0 < max t (2 * x i + R)⁻¹ := by
  have ha : 0 < 2 * x i + R := by
    have hx := compact_x_nonneg i
    linarith
  exact lt_of_lt_of_le (inv_pos.mpr ha) (le_max_right _ _)

private theorem compact_clipped_le {R : ℝ} (hr : 0 < R) (i : ℕ) (t : ℝ) :
    clipped R i t ≤ (x i + R)^2 := by
  have hx := compact_x_nonneg i
  have ha : 0 < 2 * x i + R := by linarith
  have hd := compact_den_pos hr i t
  have hy0 : 0 ≤ (max t (2 * x i + R)⁻¹)⁻¹ := (inv_pos.mpr hd).le
  have hy1 : (max t (2 * x i + R)⁻¹)⁻¹ ≤ 2 * x i + R := by
    simpa only [inv_inv] using
      (inv_le_inv₀ hd (inv_pos.mpr ha)).mpr (le_max_right t (2 * x i + R)⁻¹)
  exact sq_le_sq' (by linarith) (by linarith)

private theorem compact_small_nonneg {m : ℕ} (R : ℝ) (u : Box m) (i : ℕ) :
    0 ≤ small R u i := by
  exact Finset.le_inf' Finset.univ_nonempty _ (fun j _ => sq_nonneg _)

private theorem compact_small_le {m : ℕ} {R : ℝ} (hr : 0 < R)
    (u : Box m) (i : ℕ) : small R u i ≤ (x i + R)^2 := by
  exact (Finset.inf'_le (fun j => clipped R i (u j : ℝ))
    (Finset.mem_univ (0 : Fin (m+1)))).trans (compact_clipped_le hr i _)

private theorem compact_bound_sums {k : ℕ} {p : ℕ → ℝ} (ht : Tail k p) (R : ℝ) :
    Summable (fun i => p i * (x i + R)^2) := by
  have hw : Summable (fun i : ℕ => w (i+1) * (x i + R)^2) := by
    refine ((moments (-R-1)).summable.mul_left (1 / 2 : ℝ)).congr ?_
    intro i
    rw [w_succ]
    unfold x
    ring
  apply hw.congr_atTop
  refine Filter.eventually_atTop.2 ⟨k, ?_⟩
  intro i hi
  exact congrArg (fun z : ℝ => z * (x i + R)^2)
    (ht i (hi.trans (Nat.le_succ i))).symm

theorem small_sums {k m : ℕ} {p : ℕ → ℝ} (ht : Tail k p) (hp : ∀ i, 0 < p i)
    {R : ℝ} (hr : 0 < R) (u : Box m) :
    Summable (fun i => p i * small R u i) := by
  exact Summable.of_nonneg_of_le
    (fun i => mul_nonneg (hp i).le (compact_small_nonneg R u i))
    (fun i => mul_le_mul_of_nonneg_left (compact_small_le hr u i) (hp i).le)
    (compact_bound_sums ht R)

private theorem compact_continuous_clipped {m : ℕ} {R : ℝ} (hr : 0 < R)
    (i : ℕ) (j : Fin (m+1)) :
    Continuous (fun u : Box m => clipped R i (u j : ℝ)) := by
  have hd : Continuous (fun u : Box m => max (u j : ℝ) (2 * x i + R)⁻¹) :=
    (continuous_subtype_val.comp (continuous_apply j)).max continuous_const
  have hn : ∀ u : Box m, max (u j : ℝ) (2 * x i + R)⁻¹ ≠ 0 :=
    fun u => ne_of_gt (compact_den_pos hr i (u j : ℝ))
  exact (continuous_const.sub (hd.inv₀ hn)).pow 2

private theorem compact_continuous_small {m : ℕ} {R : ℝ} (hr : 0 < R) (i : ℕ) :
    Continuous (fun u : Box m => small R u i) := by
  exact Continuous.finset_inf'_apply Finset.univ_nonempty
    (fun j _ => compact_continuous_clipped hr i j)

private theorem compact_continuous_total {k m : ℕ} {p : ℕ → ℝ}
    (ht : Tail k p) (hp : ∀ i, 0 < p i) {R : ℝ} (hr : 0 < R) :
    Continuous (fun u : Box m => total p R u) := by
  refine continuous_tsum
    (fun i => continuous_const.mul (compact_continuous_small hr i))
    (compact_bound_sums ht R) ?_
  intro i u
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (hp i).le (compact_small_nonneg R u i))]
  exact mul_le_mul_of_nonneg_left (compact_small_le hr u i) (hp i).le

theorem compact_min {k : ℕ} {p : ℕ → ℝ} (ht : Tail k p) (hp : ∀ i, 0 < p i)
    {R : ℝ} (hr : 0 < R) (m : ℕ) :
    ∃ u : Box m, ∀ v : Box m, total p R u ≤ total p R v := by
  have hne : (Set.univ : Set (Box m)).Nonempty :=
    ⟨fun _ => ⟨0, by norm_num⟩, Set.mem_univ _⟩
  obtain ⟨u, _, hu⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Box m))).exists_isMinOn
    hne (compact_continuous_total ht hp hr).continuousOn
  exact ⟨u, fun v => hu (Set.mem_univ v)⟩

#print axioms small_sums
#print axioms compact_min

end DyadicMeans
