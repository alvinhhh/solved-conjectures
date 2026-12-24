import IrrAccounting
import IrrBalance
import IrrPlace
import IrrShape

/-! Sharp edge-deletion count when the triangular deficit exceeds twice the last partial class. -/
noncomputable section
open scoped Classical
namespace Irr
open Finset

variable {V : Type} [Fintype V]

theorem realize {m t D : ℕ} (p : Plan (m+2) t D)
    (hn : Fintype.card V = (m+2+1).choose 2 + t) :
    ∃ G : SimpleGraph V, Admissible G ∧
      2 * (G.edgeFinset.card : ℤ) = finalSum (m+2) t D := by
  obtain ⟨C,G,hC,hs,hg,ht⟩ :=
    place (sizes p) (hn.trans (sizes_sum p).symm)
      none (some none) (some (some none)) (by simp) (by simp) (by simp)
      p.x p.y p.z p.xy p.xz p.yz
  have hsum : ∀ i, (∑ x ∈ C i, valence G x) = ((C i).card : ℤ) * levels i := by
    intro i
    rw [ht i, hs i]
    exact class_totals p i
  obtain ⟨H,hcl,hval⟩ := balance C levels hC G hg hsum
  refine ⟨H,?_,?_⟩
  · intro x y hne he
    obtain ⟨i,hi,_⟩ := hC x
    obtain ⟨j,hj,_⟩ := hC y
    rw [hval i x hi, hval j y hj] at he
    have h := levels_injective m he
    subst j
    exact hcl i x hi y hj hne
  · rw [← edge_sum, sum_parts C hC, ← levels_sum p]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_congr rfl (hval i), sum_const, nsmul_eq_mul, hs]

theorem attained {l t D : ℕ} (ht : 1 ≤ t) (hd : 2*t < D) (hl : l+1 = t+D)
    (hn : Fintype.card V = (l+1).choose 2 + t) :
    ∃ G : SimpleGraph V, Admissible G ∧
      2 * (G.edgeFinset.card : ℤ) = finalSum l t D := by
  obtain ⟨m,rfl⟩ : ∃ m, l = m+2 := ⟨l-2,by omega⟩
  obtain ⟨p⟩ := plan ht hd hl
  exact realize p hn

/-- The closed formula counts deleted edges. The retained graph is the complement. -/
theorem complete_graph {h t D : ℕ} (ht : 1 ≤ t) (hd : 2*t < D) (hh : h = t+D)
    (hn : Fintype.card V = h.choose 2 + t) :
    IsLeast {k : ℕ | ∃ G : SimpleGraph V, Good Gᶜ ∧ G.edgeFinset.card = k}
      ((base (h-1) t + Deficit.ceilRoot t D - 3 * (t : ℤ) + 3).toNat / 2) := by
  have hl : h-1+1 = t+D := by omega
  have hn' : Fintype.card V = (h-1+1).choose 2 + t := by rwa [show h-1+1 = h by omega]
  obtain ⟨H,ha,he⟩ := attained ht hd hl hn'
  unfold finalSum at he
  refine ⟨⟨H,(admissible_iff H).mp ha,by omega⟩,?_⟩
  rintro k ⟨G,hg,rfl⟩
  have hb := required ht hd hl hn' G ((admissible_iff G).mpr hg)
  unfold finalSum at hb
  omega

end Irr

#print axioms Irr.realize
#print axioms Irr.attained
#print axioms Irr.complete_graph
