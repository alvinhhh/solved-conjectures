import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas

namespace ScaleWindows

/-- Shifts at which the comparison fails somewhere. -/
def badShifts (f g : ℝ → ℝ) : Set ℝ :=
  {a | ∃ t, f (t + a) < g t}

/-- Each strict comparison admits a rational separating level. -/
theorem badShifts_eq_iUnion (f g : ℝ → ℝ) :
    badShifts f g = ⋃ q : ℚ, {a : ℝ | ∃ u v : ℝ,
      f u < (q : ℝ) ∧ (q : ℝ) < g v ∧ a = u - v} := by
  ext a
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn ht
    exact Set.mem_iUnion.mpr ⟨q, t + a, t, h₁, h₂, (add_sub_cancel_left t a).symm⟩
  · intro ha
    obtain ⟨q, u, v, h₁, h₂, rfl⟩ := Set.mem_iUnion.mp ha
    refine ⟨v, ?_⟩
    rw [add_comm, sub_add_cancel]
    exact h₁.trans h₂

/-- Only the translated function needs to be continuous. -/
theorem isOpen_badShifts (f g : ℝ → ℝ) (hf : Continuous f) :
    IsOpen (badShifts f g) := by
  have e : badShifts f g = ⋃ t : ℝ, {a : ℝ | f (t + a) < g t} := by
    ext a
    simp only [badShifts, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [e]
  apply isOpen_iUnion
  intro t
  have ht : Continuous (fun a : ℝ => t + a) := continuous_const.add continuous_id
  exact isOpen_lt (hf.comp ht) continuous_const

/-- An upper bound for the failing shifts already gives comparison at the endpoint. -/
theorem upper_shift_iff (f g : ℝ → ℝ) (hf : Continuous f) (a : ℝ) :
    (∀ t z : ℝ, f z < g t → z - t ≤ a) ↔
      ∀ b : ℝ, a ≤ b → ∀ t : ℝ, g t ≤ f (t + b) := by
  constructor
  · intro h b hab t
    apply le_of_not_gt
    intro hbad
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_badShifts f g hf) b ⟨t, hbad⟩
    obtain ⟨c, hbc, hc⟩ := exists_between (lt_add_of_pos_right b hε)
    have hmem : c ∈ Metric.ball b ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hbc)]
      exact sub_lt_iff_lt_add'.mpr hc
    obtain ⟨s, hs⟩ := hball hmem
    have hca := h s (s + c) hs
    rw [add_sub_cancel_left] at hca
    exact (hab.trans_lt hbc).not_ge hca
  · intro h t z hz
    apply le_of_not_gt
    intro haz
    have hle := h (z - t) haz.le t
    rw [add_comm, sub_add_cancel] at hle
    exact hz.not_ge hle


end ScaleWindows
