import SwitchSharp
import RankSyndrome

noncomputable section
open Classical
namespace RankKernel

/-- Sharpness for all q > 3 and every q-ary Hamming length with redundancy d ≥ 2. -/
theorem small_switch_sharp (F : Type*) [Field F] [Fintype F] (hq : 3 < Fintype.card F)
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ n : ℕ, 1 + n * (Fintype.card F - 1) = Fintype.card F ^ d ∧ 2 ≤ n ∧
    ∃ (H : Submodule F (Fin n → F)) (C : Set (Fin n → F)),
      Perfect (H : Set (Fin n → F)) ∧ Perfect C ∧
      Fintype.card F * Nat.card (↥(C ∩ (H : Set (Fin n → F)))) =
        (Fintype.card F - 2) * Nat.card H ∧
      ∃ π : Fin n → Equiv.Perm F, relabel (Equiv.refl (Fin n)) π '' C = (H : Set (Fin n → F)) ∧
        Module.finrank F (affineSpan F (relabel (Equiv.refl (Fin n)) π '' C)).direction <
          Module.finrank F (affineSpan F C).direction := by
  obtain ⟨n, heq, P, hP⟩ := syndrome_exists F d
  have hn : 2 ≤ n := by
    have hpow := Nat.pow_lt_pow_right (show 1 < Fintype.card F by omega) (show 1 < d from hd)
    rw [pow_one] at hpow
    by_contra h
    have hlin := Nat.mul_le_mul_right (Fintype.card F - 1) (show n ≤ 1 by omega)
    rw [one_mul] at hlin
    omega
  let H := LinearMap.ker P
  have hp : Perfect (H : Set (Fin n → F)) := fun x => hP x 0
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({0, 1} : Finset F).card < (Finset.univ : Finset F).card by simp; omega)
  simp at hb
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨hc, hover, hundo, hr⟩ := pair_swap_sharp H hp hq (by simpa using hn)
    i 1 b one_ne_zero hb.1 (Ne.symm hb.2)
  exact ⟨n, heq, hn, H, _, hp, hc, hover, pairSwap i 1 b, hundo, hr⟩

end RankKernel
