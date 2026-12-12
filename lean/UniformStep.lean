import UniformPad

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace UniformRaise

open ParallelRates Filter Topology

def Failure (m : ℕ) : Prop :=
  ∃ r s : Fin (m+1) → ℝ,
    (∀ i, 0 < r i) ∧ Monotone r ∧ (∀ i, 0 < s i) ∧ Monotone s ∧
    (∀ i, s i = r i + 1) ∧ Basic (fun i => s i - r i) ∧ LLarger r s ∧
    (∀ t : ℝ, 0 < t → 0 < density r t ∧ 0 < density s t) ∧ ¬ LR r s

private theorem sorted_pad {m : ℕ} {r : Fin (m+1) → ℝ} (hr : Monotone r)
    {z : ℝ} (hz : r (Fin.last m) ≤ z) :
    Monotone (Fin.snoc (α := fun _ => ℝ) r z) := by
  intro i j hij
  cases i using Fin.lastCases with
  | last => rw [le_antisymm hij (Fin.le_last j)]
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_castSucc, Fin.snoc_last]
      exact (hr (Fin.le_last i)).trans hz
    | cast j =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hr hij

private theorem shift_order {m : ℕ} {r s : Fin (m+1) → ℝ} (h : ∀ i, s i = r i + 1) :
    Basic (fun i => s i - r i) ∧ LLarger r s := by
  have hb : Basic (fun i => s i - r i) := by
    simpa [h, rates] using common_basic m 0 0
  refine ⟨hb, 1, fun _ => 1, fun _ i => s i - r i, fun _ => zero_le_one, fun _ => hb, ?_⟩
  intro i
  simp only [Fin.sum_univ_one, one_mul]

theorem step {m : ℕ} (h : Failure m) : Failure (m+1) := by
  obtain ⟨r, s, hr, hmr, hs, hms, hshift, _, _, hd, hfail⟩ := h
  let R (z : ℝ) := Fin.snoc (α := fun _ => ℝ) r z
  let S (z : ℝ) := Fin.snoc (α := fun _ => ℝ) s (z + 1)
  have hlim (t : ℝ) (ht : 0 < t) :
      Tendsto (fun z => density (R z) t / density (S z) t) atTop
        (𝓝 (density r t / density s t)) := by
    have hadd : Tendsto (fun z : ℝ => z + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_id
    exact (density_pad r hr ht).div ((density_pad s hs ht).comp hadd) (hd t ht).2.ne'
  -- If every sufficiently large extension were ordered, so would be its pointwise limit.
  have hex : ∃ z : ℝ, r (Fin.last m) ≤ z ∧ ¬ LR (R z) (S z) := by
    by_contra! hall
    apply hfail
    intro x hx y hy hxy
    apply le_of_tendsto_of_tendsto (hlim x hx) (hlim y hy)
    filter_upwards [eventually_ge_atTop (r (Fin.last m))] with z hz
    exact hall z hz hx hy hxy
  obtain ⟨z, hz, hbad⟩ := hex
  have hz0 := (hr _).trans_le hz
  have hz1 := add_pos hz0 zero_lt_one
  have hR : ∀ i, 0 < R z i := by
    intro i
    cases i using Fin.lastCases with
    | last => simpa only [R, Fin.snoc_last] using hz0
    | cast i => simpa only [R, Fin.snoc_castSucc] using hr i
  have hS : ∀ i, S z i = R z i + 1 := by
    intro i
    cases i using Fin.lastCases with
    | last => simp only [S, R, Fin.snoc_last]
    | cast i => simpa only [S, R, Fin.snoc_castSucc] using hshift i
  obtain ⟨hb, hl⟩ := shift_order hS
  refine ⟨R z, S z, hR, sorted_pad hmr hz, ?_, sorted_pad hms ?_, hS, hb, hl, ?_, hbad⟩
  · intro i
    rw [hS]
    exact add_pos (hR i) zero_lt_one
  · rw [hshift]
    exact add_le_add_left hz 1
  · intro t ht
    exact ⟨density_pad_pos r hr (fun u hu => (hd u hu).1) hz0 ht,
      density_pad_pos s hs (fun u hu => (hd u hu).2) hz1 ht⟩

#print axioms Failure
#print axioms step

end UniformRaise
