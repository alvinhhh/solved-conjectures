import StreamShift
import WeightedSuffix
import StreamVolume

/-! Multiplicity of a single fixed block, with the height measured on one
distinguished member of its fiber. -/
noncomputable section
namespace BinomialRows.Stream
open Finset Weighted
variable {α : Type*} [LinearOrder α] [Fintype α] {z : α} {d n P ℓ a : ℕ} [NeZero P]

theorem local_estimate (hℓ : 0 < ℓ) (hd : 1 ≤ d) (hl : ℓ ≤ n)
    (hz : n^d ≤ ℓ^(d+1)) (hp : n^(d+1) ≤ P)
    (u l : Grid z d P → List α) (c : Grid z d P)
    (hsize : ∀ e, (u e).length = (u c).length)
    (hword : ∀ e, ∃ v, StreamWord z n d (ranks n e) (u e ++ l e ++ v))
    (hc : Contains z a (width d ℓ) (u c) (l c)) (hb : a + width d ℓ ≤ n) :
    (ℓ ^ upper_degree d) ^ Fintype.card (Other z) * freq l c ≤
      Fintype.card (Grid z d P) *
      (packFactor (Fintype.card (Other z)) d * n^lower_degree d) ^ Fintype.card (Other z) *
      2 ^ ((d+2) * Fintype.card (Other z) * height n a ℓ hℓ c) := by
  let S := univ.filter fun e => l e = l c
  let s := fun e => shift (u c) (u e) z
  let t := fun e => fun j : Other z => shift (u c) (u e) j.val
  have hsum : ∀ e ∈ S, s e + ∑ j, t e j = 0 := fun e _ => shift_sum _ (hsize e).symm
  have ha : ∀ e ∈ S, Agrees n a ℓ c e (s e) (t e) := by
    intro e he
    obtain ⟨v,hv⟩ := hword c
    obtain ⟨v',hv'⟩ := hword e
    rw [(mem_filter.mp he).2] at hv'
    exact hc.matching hv hv'
  have card : Fintype.card (Grid z d P) = (P^(d+1))^Fintype.card (Other z) := by
    simp [Grid,Column,Fintype.card_pi,ZMod.card]
  rw [card]
  exact from_volume hd hℓ hl hp
    (packed c (hℓ.trans_le hl) hℓ hd (height_spec n a ℓ hℓ c) hb hl hz
      (Nat.pow_pos (by decide)) S s t hsum ha)

end BinomialRows.Stream

#print axioms BinomialRows.Stream.local_estimate
