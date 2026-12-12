import DyadicCompact

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace DyadicMeans
variable {m k : ℕ} {p : ℕ → ℝ} {R : ℝ}

private theorem x_ge (i : ℕ) : (1 : ℝ) ≤ x i :=
  le_add_of_nonneg_left (Nat.cast_nonneg _)

private theorem cap (i : ℕ) (z : ℝ) (hz : z ≤ (2 * x i + R)⁻¹) :
    clipped R i z = (x i + R)^2 := by
  rw [clipped, max_eq_right hz, inv_inv]
  ring

private def encode (a : Code m) : Box m := fun j =>
  ⟨(max 1 (a j))⁻¹, (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).le,
    inv_le_one_of_one_le₀ (le_max_left _ _)⟩

private theorem encode_le (hr : 0 < R) (a : Code m) (i : ℕ) :
    small R (encode a) i ≤ nearest a i := by
  obtain ⟨j, hj⟩ := nearest_attains a i
  rw [hj]
  apply (Finset.inf'_le (fun j => clipped R i (encode a j : ℝ)) (Finset.mem_univ j)).trans
  change clipped R i (max 1 (a j))⁻¹ ≤ (x i - a j)^2
  have hx := x_ge i
  have ha : 0 < max 1 (a j) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hb : 0 < 2 * x i + R := by linarith
  rcases le_total (max 1 (a j))⁻¹ (2 * x i + R)⁻¹ with hz|hz
  · rw [cap _ _ hz]
    have hle := (inv_le_inv₀ ha hb).mp hz
    have hj' : 2 * x i + R ≤ a j := (le_max_iff.mp hle).resolve_left (by linarith)
    rw [← neg_sq (x i - a j)]
    exact sq_le_sq' (by linarith) (by linarith)
  · rw [clipped, max_eq_left hz, inv_inv]
    rcases le_total 1 (a j) with hc|hc
    · rw [max_eq_right hc]
    · rw [max_eq_left hc]
      exact sq_le_sq' (by linarith) (by linarith)

private theorem total_le (ht : Tail k p) (hp : ∀ i, 0 < p i) (hr : 0 < R)
    (a : Code m) : total p R (encode a) ≤ cost p a :=
  Summable.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (encode_le hr a i) (hp i).le)
    (small_sums ht hp hr _) (sums ht hp a)

private theorem recover_le (hr : 0 < R) (u : Box m)
    (hu : small R u 0 < (x 0 + R)^2) (i : ℕ) :
    nearest (fun j => (u j : ℝ)⁻¹) i ≤ small R u i := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j => clipped R 0 (u j : ℝ))
  have hj' : (2 * x 0 + R)⁻¹ < (u j : ℝ) := by
    by_contra! h
    have he : small R u 0 = (x 0+R)^2 := hj.trans (cap 0 _ h)
    exact hu.ne he
  have hx : x 0 = 1 := by norm_num [x]
  have hpos : 0 < 2 * x 0 + R := by linarith
  have hu0 : 0 ≤ (u j : ℝ)⁻¹ := inv_nonneg.mpr (u j).property.1
  have hu1 : (u j : ℝ)⁻¹ ≤ 2*x 0+R := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hpos) hj'.le
  let a : Code m := fun j => (u j : ℝ)⁻¹
  have hb : nearest a i ≤ (x i + R)^2 := by
    apply (nearest_le a i j).trans
    change (x i - (u j : ℝ)⁻¹)^2 ≤ _
    have h := x_ge i
    exact sq_le_sq' (by linarith) (by linarith)
  apply Finset.le_inf'
  intro l _
  rcases le_total (u l : ℝ) (2 * x i + R)⁻¹ with h|h
  · rw [cap i _ h]
    exact hb
  · rw [clipped, max_eq_left h]
    exact nearest_le a i l

theorem best_exists (ht : Tail k p) (hp : ∀ i, 0 < p i) (m : ℕ) :
    ∃ a : Code m, Best p a := by
  let b : Code m := fun _ => 1
  let R := |cost p b / p 0| + 1
  have hr : 0 < R := by unfold R; positivity
  have hR : cost p b < p 0 * (x 0 + R)^2 := by
    rw [mul_comm, ← div_lt_iff₀ (hp 0)]
    have he := le_abs_self (cost p b / p 0)
    have hx : x 0 = 1 := by norm_num [x]
    have hl : cost p b / p 0 < R := by unfold R; linarith
    rw [hx]
    nlinarith [sq_nonneg R]
  obtain ⟨u, hu⟩ := compact_min ht hp hr m
  have hmin (a : Code m) : total p R u ≤ cost p a :=
    (hu (encode a)).trans (total_le ht hp hr a)
  have hnn (i : ℕ) : 0 ≤ small R u i :=
    Finset.le_inf' Finset.univ_nonempty _ (fun _ _ => sq_nonneg _)
  have hzero : p 0 * small R u 0 ≤ total p R u := by
    simpa only [total, Finset.sum_singleton] using
      (small_sums ht hp hr u).sum_le_tsum ({0} : Finset ℕ)
        (fun j _ => mul_nonneg (hp j).le (hnn j))
  have hlt := lt_of_mul_lt_mul_left ((hzero.trans (hmin b)).trans_lt hR) (hp 0).le
  let a : Code m := fun j => (u j : ℝ)⁻¹
  have hle : cost p a ≤ total p R u := Summable.tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_left (recover_le hr u hlt i) (hp i).le)
    (sums ht hp a) (small_sums ht hp hr u)
  exact ⟨a, fun c => hle.trans (hmin c)⟩

#print axioms best_exists
end DyadicMeans
