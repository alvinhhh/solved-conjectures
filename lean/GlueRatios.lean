import GluePerturb

/-! Limits of relative primitive counts are unchanged by bounded strip errors. -/

open Finset Filter Topology
noncomputable section
namespace Gluing

def count (P : ℕ → ℕ → Prop) (N : ℕ) : ℝ := #(primitive P (N-1))
def rate (P : ℕ → ℕ → Prop) (N : ℕ) : ℝ := count P N / total (N-1)

variable {P Q : ℕ → ℕ → Prop} {v : ℝ} {a b c d K : ℕ}

theorem rate_transfer (ha : 0<a) (hb : 0<b)
    (h : ∀ x ≥ K, ∀ y ≥ K, (c*x + K ≤ b*y ∨ b*y + K < c*x) →
      (a*y + K ≤ d*x ∨ d*x + K < a*y) → Nat.Coprime x y → (P x y ↔ Q x y))
    (hq : Tendsto (rate Q) atTop (𝓝 v)) : Tendsto (rate P) atTop (𝓝 v) := by
  let f := fun n => (#(primitive P n) : ℝ) - #(primitive Q n)
  have hf : Tendsto (fun n => f n / total n) atTop (𝓝 0) := by
    apply ratio_of_discrepancy f 0 (6*(K:ℝ)+2)
    intro n hn
    rw [zero_mul, sub_zero]
    exact (perturb ha hb h n).trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hn))))
  have sub : Tendsto (fun n => rate P n - rate Q n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, f, sub_div, rate, count] using
      hf.comp (tendsto_sub_atTop_nat 1)
  simpa using sub.add hq

theorem rate_all : Tendsto (rate allPoints) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp : 0 < ((n-1:ℕ) : ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  have ht : 0 < total (n-1) := lt_of_lt_of_le (by positivity) (total_lower (n-1) (by omega))
  exact (div_self ht.ne').symm

theorem rate_none : Tendsto (rate (fun _ _ => False)) atTop (𝓝 0) := by
  have h (n : ℕ) : lattice (fun _ _ => False) n = ∅ := by simp [lattice]
  apply tendsto_const_nhds.congr'
  exact Eventually.of_forall (fun n => by simp [rate, count, primitive, h])

theorem count_ratio (hp : Tendsto (rate P) atTop (𝓝 v))
    (hq : Tendsto (rate Q) atTop (𝓝 1)) :
    Tendsto (fun n => count P n / count Q n) atTop (𝓝 v) := by
  have h := hp.div hq (by norm_num)
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hpos : 0 < ((n-1:ℕ) : ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  have ht : 0 < total (n-1) := lt_of_lt_of_le (by positivity) (total_lower (n-1) (by omega))
  exact div_div_div_cancel_right₀ ht.ne' _ _

theorem count_compl (P Q : ℕ → ℕ → Prop) (N : ℕ) :
    count (fun x y => P x y ∧ ¬ Q x y) N =
      count P N - count (fun x y => P x y ∧ Q x y) N := by
  classical
  have sub : primitive (fun x y => P x y ∧ Q x y) (N-1) ⊆ primitive P (N-1) := by
    rintro ⟨x,y⟩ h
    simp only [primitive, mem_filter, mem_lattice] at h ⊢
    exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1⟩, h.2⟩
  have eq : primitive (fun x y => P x y ∧ ¬ Q x y) (N-1) =
      primitive P (N-1) \ primitive (fun x y => P x y ∧ Q x y) (N-1) := by
    ext ⟨x,y⟩
    rw [Finset.mem_sdiff]
    simp only [primitive, mem_filter, mem_lattice]
    tauto
  unfold count
  rw [eq, card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)]

#print axioms rate_transfer
#print axioms count_ratio
#print axioms count_compl
end Gluing
end
