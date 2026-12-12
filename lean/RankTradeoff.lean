import RankDefect
import RankMultiPerfect
import RankMultiEmpty
import RankMultiFull
import RankMultiRank
import RankMultiExact
import RankProjectiveFull
import RankSyndrome
import Mathlib.Tactic.Ring

noncomputable section
open Classical

namespace RankKernel

private theorem length_product (q k t r s : ℕ)
    (hk : 1 + k * (q-1) = q ^ r) (ht : 1 + t * (q-1) = q ^ s) :
    1 + (k * q ^ s + t) * (q - 1) = q ^ (r+s) := by
  calc
    _ = (1 + t * (q-1)) + k * (q-1) * q ^ s := by ring
    _ = (1 + k * (q-1)) * q ^ s := by rw [ht]; ring
    _ = _ := by rw [hk, pow_add]

private theorem dimensional_equality {F J : Type} [Field F] [Fintype F] [Fintype J]
    (hq : 4 < Fintype.card F)
    {C : Set (J → F)} (hp : Perfect C) (hc : Conic C) (hf : affineSpan F C = ⊤)
    {r s t : ℕ} (hm : 2 ≤ r + s)
    (ht : 1 + t * (Fintype.card F - 1) = Fintype.card F ^ s)
    (hn : 1 + Fintype.card J * (Fintype.card F - 1) = Fintype.card F ^ (r+s))
    (hl : t ≤ Module.finrank F (translationKernel C) + s)
    (σ : Equiv.Perm J) (π : J → Equiv.Perm F)
    (he : Module.finrank F (affineSpan F (relabel σ π '' C)).direction + r = Fintype.card J) :
    Module.finrank F (translationKernel C) + s = t := by
  let d := r+s-1
  have hd : d + 1 = r + s := by omega
  have h3 : 3 ≤ Fintype.card F ^ d := by
    have h := Nat.pow_le_pow_right (show 0 < Fintype.card F by omega)
      (show 1 ≤ d by omega)
    rw [pow_one] at h
    omega
  have hH : Fintype.card F * Fintype.card F ^ d =
      1 + Fintype.card J * (Fintype.card F - 1) := by
    rw [hn, ← hd, pow_succ, mul_comm]
  have h := rank_defect_bound hp hc hf d h3 hH σ π
  have eq : d + 1 -
      (Fintype.card J - Module.finrank F (affineSpan F (relabel σ π '' C)).direction) = s := by
    omega
  have bound := h.2
  rw [eq, ← ht, Nat.add_sub_cancel_left,
    Nat.mul_div_cancel _ (show 0 < Fintype.card F - 1 by omega)] at bound
  exact Nat.le_antisymm bound hl

/-- The sharp kernel bound is attained for every possible positive defect r.
Here r+s is the syndrome dimension of the original Hamming parameters. -/
theorem tradeoff (F : Type) [Field F] [Fintype F] (hq : 4 < Fintype.card F)
    (r s : ℕ) (hr : 1 ≤ r) (hm : 2 ≤ r+s) :
    ∃ k t : ℕ, 1 + k * (Fintype.card F - 1) = Fintype.card F ^ r ∧
      1 + t * (Fintype.card F - 1) = Fintype.card F ^ s ∧
      let J := (Fin k × (Fin s → F)) ⊕ Fin t
      1 + Fintype.card J * (Fintype.card F - 1) = Fintype.card F ^ (r+s) ∧
      ∃ C : Set (J → F), Perfect C ∧ Conic C ∧ affineSpan F C = ⊤ ∧
        Module.finrank F (translationKernel C) + s = t ∧
        ∃ (σ : Equiv.Perm J) (π : J → Equiv.Perm F),
          Module.finrank F (affineSpan F (relabel σ π '' C)).direction + r =
          Fintype.card J := by
  obtain ⟨k, hk, Q, hQ⟩ := syndrome_exists F r
  obtain ⟨t, ht, P, hP⟩ := syndrome_exists F s
  have kp : 0 < k := by
    have h := Nat.pow_le_pow_right (show 0 < Fintype.card F by omega) hr
    rw [pow_one] at h
    by_contra! hzero
    rw [show k = 0 by omega, zero_mul] at hk
    omega
  let : Nonempty (Fin k) := ⟨⟨0, kp⟩⟩
  let J := (Fin k × (Fin s → F)) ⊕ Fin t
  have hn : 1 + Fintype.card J * (Fintype.card F - 1) = Fintype.card F ^ (r+s) := by
    simpa [J] using length_product _ _ _ _ _ hk ht
  have hf : affineSpan F (multiCode P Q) = ⊤ := by
    by_cases hs : s = 0
    · subst s
      have ht0 : t = 0 := by
        have hz : t * (Fintype.card F - 1) = 0 := by simpa using ht
        exact (Nat.mul_eq_zero.mp hz).resolve_right (by omega)
      subst t
      exact multi_full_empty P Q (projective_full Q hQ hq (by simpa using hm))
    · let : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
      convert multi_full P Q hP hq using 2
      congr 1
      exact Subsingleton.elim _ _
  have hp := multi_perfect P Q hP hQ
  have hc := multi_conic P Q
  have hl := multi_kernel_lower P Q
  rw [Fintype.card_fin, Fintype.card_fin] at hl
  obtain ⟨σ, π, he⟩ := multi_drop_exact P Q hP hQ hq
  rw [Fintype.card_fin] at he
  exact ⟨k, t, hk, ht, hn, multiCode P Q, hp, hc, hf,
    dimensional_equality hq hp hc hf hm ht hn hl σ π he, σ, π, he⟩

end RankKernel
