import FoldDivision
import FoldStars
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-! Counting nonnegative weighted sums by taking all weights to a common multiple. -/

noncomputable section
open scoped Classical
namespace FoldGap

variable {ι : Type} [Fintype ι]

theorem scaled_finite (ι : Type) [Fintype ι] {L : ℕ} (hL : 0 < L) (b n : ℕ) :
    Finite {u : ι → ℕ // b + L * (∑ i, u i) = n} := by
  let := weak_finite (ι := ι) ((n - b) / L)
  let f : {u : ι → ℕ // b + L * (∑ i, u i) = n} →
      {u : ι → ℕ // ∑ i, u i = (n - b) / L} :=
    fun ⟨u, hu⟩ => ⟨u, by rw [← hu, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hL]⟩
  refine Finite.of_injective f ?_
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  exact Subtype.ext (show x = y from congrArg (fun z => z.val) h)

private theorem sigma_finite {α : Type} [Fintype α] {β : α → Type}
    (h : ∀ a, Finite (β a)) : Finite (Σ a, β a) := by
  let _ (a : α) : Fintype (β a) := @Fintype.ofFinite _ (h a)
  infer_instance

/-- A quotient vector contributes only when the budget is large enough
and the unspent part is divisible by L. -/
def blocks (k L b n : ℕ) : ℕ :=
  if b ≤ n ∧ L ∣ n - b then ((n - b) / L + k - 1).choose (k - 1) else 0

def weightedCount (w : ι → ℕ) (L b n : ℕ) : ℕ :=
  ∑ t : ((i : ι) → Fin (L / w i)),
    blocks (Fintype.card ι) L (b + ∑ i, w i * (t i).val) n

theorem weighted_finite (w : ι → ℕ) {L : ℕ} (hL : 0 < L) (hw : ∀ i, w i ∣ L)
    (b n : ℕ) : Finite {f : ι → ℕ // b + ∑ i, w i * f i = n} := by
  let ftn (t : (i : ι) → Fin (L / w i)) :=
    scaled_finite ι hL (b + ∑ i, w i * (t i).val) n
  exact @Finite.of_equiv _ _ (sigma_finite ftn) (weightedEquiv w hL hw b n).symm

theorem weighted_card [Nonempty ι] (w : ι → ℕ) {L : ℕ} (hL : 0 < L)
    (hw : ∀ i, w i ∣ L) (b n : ℕ) :
    Nat.card {f : ι → ℕ // b + ∑ i, w i * f i = n} = weightedCount w L b n := by
  let (t : (i : ι) → Fin (L / w i)) :=
    scaled_finite ι hL (b + ∑ i, w i * (t i).val) n
  rw [Nat.card_congr (weightedEquiv w hL hw b n), Nat.card_sigma, weightedCount]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [card_scaled_sum ι hL, blocks, weak_card]

variable {α : Type} [Fintype α]

/-- The index is retained. Distinct inputs are counted separately even if
two choices of residues and quotients have the same output. -/
theorem indexed_card [Nonempty ι] (w : ι → ℕ) {L : ℕ} (hL : 0 < L)
    (hw : ∀ i, w i ∣ L) (b : α → ℕ) (n : ℕ) :
    Nat.card {p : α × (ι → ℕ) // b p.1 + ∑ i, w i * p.2 i = n} =
      ∑ a : α, weightedCount w L (b a) n := by
  let (a : α) := weighted_finite w hL hw (b a) n
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    (fun a (u : ι → ℕ) => b a + ∑ i, w i * u i = n)), Nat.card_sigma]
  exact Finset.sum_congr rfl (fun a _ => weighted_card w hL hw (b a) n)

theorem indexed_finite (w : ι → ℕ) {L : ℕ} (hL : 0 < L)
    (hw : ∀ i, w i ∣ L) (b : α → ℕ) (n : ℕ) :
    Finite {p : α × (ι → ℕ) // b p.1 + ∑ i, w i * p.2 i = n} := by
  let ftn (a : α) := weighted_finite w hL hw (b a) n
  exact @Finite.of_equiv _ _ (sigma_finite ftn) (Equiv.subtypeProdEquivSigmaSubtype
    (fun a (u : ι → ℕ) => b a + ∑ i, w i * u i = n)).symm

end FoldGap
