import HungRank

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace HungSample
open MeasureTheory Finset Set
open scoped Classical

variable {n i : ℕ}

/-- The largest observation at or below the rank attains it, even with ties. -/
private theorem rank_coordinate (x : Fin n → ℝ) (hi : 1 ≤ i) (hn : i ≤ n) :
    ∃ j, rankVal x i = x j := by
  let below := Finset.univ.filter fun j => x j ≤ rankVal x i
  have hc : i ≤ below.card := (rank_le_iff x hi hn _).mp le_rfl
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image below x (Finset.card_pos.mp (hi.trans hc))
  refine ⟨j, le_antisymm ((rank_le_iff x hi hn _).mpr ?_) (Finset.mem_filter.mp hj).2⟩
  exact hc.trans (Finset.card_le_card fun k hk =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax k hk⟩)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ}

private theorem rank_ae_of_ae {p : ℝ → Prop} (hp : ∀ᵐ y ∂μ, p y)
    (hi : 1 ≤ i) (hn : i ≤ n) : ∀ᵐ x ∂sample μ n, p (rankVal x i) := by
  have hall : ∀ᵐ x ∂sample μ n, ∀ j, p (x j) :=
    ae_all_iff.mpr fun j =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => μ) (i := j)).eventually hp
  filter_upwards [hall] with x hx
  obtain ⟨j, hj⟩ := rank_coordinate x hi hn
  rw [hj]
  exact hx j

private theorem rank_norm_bound (hb : ∀ᵐ y ∂μ, y ∈ Set.Icc a b) (hi : 1 ≤ i) (hn : i ≤ n) :
    ∀ᵐ x ∂sample μ n, ‖rankVal x i‖ ≤ max |a| |b| := by
  filter_upwards [rank_ae_of_ae hb hi hn] with x hx
  rw [Real.norm_eq_abs]
  exact abs_le_max_abs_abs hx.1 hx.2

theorem rank_integrable (hb : ∀ᵐ y ∂μ, y ∈ Set.Icc a b) (hi : 1 ≤ i) (hn : i ≤ n) :
    Integrable (fun x => rankVal x i) (sample μ n) :=
  Integrable.of_bound (rank_measurable hi hn).aestronglyMeasurable _ (rank_norm_bound hb hi hn)

theorem rank_sq_integrable (hb : ∀ᵐ y ∂μ, y ∈ Set.Icc a b) (hi : 1 ≤ i) (hn : i ≤ n) :
    Integrable (fun x => (rankVal x i) ^ 2) (sample μ n) := by
  have h := rank_integrable hb hi hn
  simpa only [pow_two] using h.bdd_mul h.aestronglyMeasurable (rank_norm_bound hb hi hn)

theorem rank_adjacent_integrable (hb : ∀ᵐ y ∂μ, y ∈ Set.Icc a b) (hi : 1 ≤ i) (hn : i < n) :
    Integrable (fun x => rankVal x i * rankVal x (i + 1)) (sample μ n) :=
  (rank_integrable (i := i + 1) (n := n) hb (Nat.succ_pos i) hn).bdd_mul
    (rank_measurable hi hn.le).aestronglyMeasurable (rank_norm_bound hb hi hn.le)

theorem rank_variance_pos [NullSingletonClass μ] (hb : ∀ᵐ y ∂μ, y ∈ Set.Icc a b)
    (hi : 1 ≤ i) (hn : i ≤ n) :
    0 < (∫ x, (rankVal x i) ^ 2 ∂sample μ n) - (∫ x, rankVal x i ∂sample μ n) ^ 2 := by
  let X := fun x : Fin n → ℝ => rankVal x i
  let m := ∫ x, X x ∂sample μ n
  have hX : Integrable X (sample μ n) := rank_integrable hb hi hn
  have hX2 : Integrable (fun x => X x ^ 2) (sample μ n) := rank_sq_integrable hb hi hn
  have hlin := hX.const_mul (2 * m)
  have hc : Integrable (fun _ => m ^ 2) (sample μ n) := integrable_const _
  have hexpand : (fun x => (X x - m) ^ 2) = (fun x => X x ^ 2 - 2 * m * X x + m ^ 2) := by
    funext x
    ring
  have hsq : Integrable (fun x => (X x - m) ^ 2) (sample μ n) := by
    rw [hexpand]
    exact (hX2.sub' hlin).add hc
  have hnonneg : 0 ≤ (fun x => (X x - m) ^ 2) := fun _ => sq_nonneg _
  calc
    0 < ∫ x, (X x - m) ^ 2 ∂sample μ n := by
      refine lt_of_le_of_ne (integral_nonneg hnonneg) ?_
      intro hz
      have hzero := (integral_eq_zero_iff_of_nonneg hnonneg hsq).mp hz.symm
      have hne : ∀ᵐ x ∂sample μ n, X x ≠ m := rank_ae_of_ae (μ.ae_ne m) hi hn
      obtain ⟨x, hx, hx0⟩ := (hne.and hzero).exists
      exact (pow_ne_zero 2 (sub_ne_zero.mpr hx)) hx0
    _ = (∫ x, (rankVal x i) ^ 2 ∂sample μ n) - (∫ x, rankVal x i ∂sample μ n) ^ 2 := by
      rw [hexpand, integral_add (hX2.sub' hlin) hc, integral_sub hX2 hlin,
        integral_const_mul, integral_const, probReal_univ, one_smul]
      dsimp only [m, X]
      ring

end HungSample
