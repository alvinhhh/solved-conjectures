import WeightedCut

namespace BinomialRows.Weighted

open Finset

/-- Number of sample indices that carry the same label as the given index. -/
def freq {ι α : Type*} [Fintype ι] [DecidableEq α] (w : ι → α) (i : ι) : ℕ :=
  (univ.filter (fun j => w j = w i)).card

theorem freq_pos {ι α : Type*} [Fintype ι] [DecidableEq α] (w : ι → α) (i : ι) :
    0 < freq w i :=
  card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

/-- Prepending a block of fixed length preserves the number of suffixes and
determines the block label from the resulting word. -/
theorem suffix_step {ι γ α : Type*} [Fintype ι] [DecidableEq γ] [DecidableEq α]
    (c : ι → γ) (w : ι → List α) (T V : ι → Finset (List α))
    (hT : ∀ i, (T i).Nonempty)
    (hcol : ∀ i j, c i = c j → T i = T j)
    (hsub : ∀ i, ∀ v ∈ V i, w i ++ v ∈ T i)
    (hlen : ∀ i j, (w i).length = (w j).length) :
    (∑ i, ((V i).card : ℝ) / ((freq w i : ℝ) * (T i).card)) ≤
      ((univ.image c).card : ℝ) := by
  let U := fun i => (V i).image (fun v => w i ++ v)
  have hcard (i : ι) : (U i).card = (V i).card :=
    card_image_of_injective _ (fun _ _ h => List.append_cancel_left h)
  have hmem : ∀ i, U i ⊆ T i := by
    intro i v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    exact hsub i u hu
  have huniq : ∀ i j, ∀ v ∈ U i, v ∈ U j → w i = w j := by
    intro i j v hi hj
    obtain ⟨a, _, ha⟩ := mem_image.mp hi
    obtain ⟨b, _, hb⟩ := mem_image.mp hj
    exact List.append_inj_left (ha.trans hb.symm) (hlen i j)
  simpa only [hcard, freq] using cut_sum c w T U hT hcol hmem huniq

end BinomialRows.Weighted
