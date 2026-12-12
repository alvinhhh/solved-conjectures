import WeightedSuffix
import WeightedChain

namespace BinomialRows.Weighted

open Finset

/-- Bound the number of indexed paths by the colors at the cuts, the initial
suffix counts and the block label multiplicities. There are r transitions
between r + 1 nonempty suffix sets for each index. -/
theorem path_bound {ι γ α : Type*} [Fintype ι] [Nonempty ι] [DecidableEq γ] [DecidableEq α]
    (r S G : ℕ) (c : ℕ → ι → γ) (w : ℕ → ι → List α) (T : ℕ → ι → Finset (List α))
    (hT : ∀ b, b ≤ r → ∀ i, (T b i).Nonempty)
    (hg : ∀ i, (T 0 i).card ≤ G)
    (hc : ∀ b, b < r → (univ.image (c b)).card ≤ S)
    (hcol : ∀ b, b < r → ∀ i j, c b i = c b j → T b i = T b j)
    (hsub : ∀ b, b < r → ∀ i, ∀ v ∈ T (b+1) i, w b i ++ v ∈ T b i)
    (hlen : ∀ b, b < r → ∀ i j, (w b i).length = (w b j).length) :
    Fintype.card ι ^ (Fintype.card ι * r) ≤
      S ^ (Fintype.card ι * r) * G ^ Fintype.card ι *
        (∏ b ∈ range r, ∏ i, freq (w b) i) := by
  refine chain (fun b i => (T b i).card) (fun b => freq (w b)) r S G
    (fun b hb i => card_pos.mpr (hT b hb i)) (fun b _ => freq_pos (w b)) hg ?_
  intro b hb
  exact (suffix_step (c b) (w b) (T b) (T (b+1)) (hT b hb.le)
    (hcol b hb) (hsub b hb) (hlen b hb)).trans (Nat.cast_le.mpr (hc b hb))

end BinomialRows.Weighted
