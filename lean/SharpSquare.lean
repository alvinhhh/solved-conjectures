import SharpBridges
import Mathlib.GroupTheory.Index

/-! Exchange a step projection and a period projection by passing to
their join. The two kernels meet just in the common starting subgroup. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G]
variable {H T K : AddSubgroup G} {A : Set G}

theorem square_inf (ha : A.Nonempty) (ht : H ≤ T) (hk : H ≤ K)
    (p : T ≤ phase H A) (inj : Thin H K A) : K ⊓ T = H := by
  apply le_antisymm _ (le_inf hk ht)
  intro x hx
  obtain ⟨a,h⟩ := ha
  obtain ⟨b,hb,e⟩ := absorb p h hx.2
  have ab : a - b ∈ K := by
    have s := K.sub_mem (hk e) hx.1
    rwa [show a + x - b - x = a - b by abel] at s
  have u := H.sub_mem e (inj a h b hb ab)
  rwa [show a + x - b - (a - b) = x by abel] at u

theorem square_phase (hk : H ≤ K) (p : T ≤ phase H A) :
    K ⊔ T ≤ phase K A := sup_le (le_phase _ _) (p.trans (phase_mono A hk))

theorem square_thin (ht0 : H ≤ T) (hk : H ≤ K) (p : T ≤ phase H A) (inj : Thin H K A) :
    Thin T (K ⊔ T) A := by
  intro a ha b hb e
  obtain ⟨k,hk0,t,ht,eq⟩ := AddSubgroup.mem_sup.mp e
  obtain ⟨c,hc,u⟩ := absorb p hb ht
  have ac : a - c ∈ K := by
    rw [show a - c = (a-b) - t + (b+t-c) by abel,← eq,add_sub_cancel_right]
    exact K.add_mem hk0 (hk u)
  have m := H.sub_mem (inj a ha c hc ac) u
  have w := T.add_mem (show a - c - (b+t-c) ∈ T from ht0 m) ht
  rwa [show a - c - (b+t-c) + t = a-b by abel] at w

theorem palette_index (K T : AddSubgroup G) : Nat.card (Palette K T) = K.relIndex T := by
  have ker : (red K).ker = K := by
    ext x
    exact red_zero
  rw [Palette,← AddSubgroup.relIndex_ker,ker]

theorem factor_index (K T : AddSubgroup G) (A : Set G) :
    factor K T A = K.relIndex T ^ (size T A - 1) := by
  rw [factor,palette_index]

theorem square_index (hi : K ⊓ T = H) : K.relIndex (K ⊔ T) = H.relIndex T := by
  rw [AddSubgroup.relIndex_sup_left,← hi,AddSubgroup.inf_relIndex_right]

theorem square_index_symm (hi : K ⊓ T = H) : T.relIndex (K ⊔ T) = H.relIndex K := by
  rw [AddSubgroup.relIndex_sup_right,← hi,AddSubgroup.inf_relIndex_left]

theorem index_strict [Finite G] (hk : H < K) : 2 ≤ H.relIndex K := by
  have h : 0 < H.relIndex K := by rw [← palette_index]; exact Nat.card_pos
  have n : H.relIndex K ≠ 1 := fun e => hk.not_ge (AddSubgroup.relIndex_eq_one.mp e)
  omega


end SharpSeries
