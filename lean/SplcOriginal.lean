import SplcSchedule
import SplcParameters

/-! No new slope height is needed in the table produced from personal
schedules. At a tied breakpoint take the first segment ending there. -/
namespace SplcMarket.Schedule

variable {m : ℕ}

theorem retained_rate {l : Fin m → ℚ} (hl : ∀ k, 0 ≤ l k) (s : Fin m → ℚ)
    {b : ℚ} (hb : 0 < b) (he : b ≤ ∑ k, l k) :
    ∃ i, (∑ k : Fin m, if b ≤ running l (k.val+1) then
      s k - marginal s (k.val+1) else 0) = s i := by
  have hm : 0 < m := by
    by_contra! h
    have h₀ : m = 0 := by omega
    subst m
    simp at he
    exact hb.not_ge he
  let U := Finset.univ.filter (fun i : Fin m => b ≤ running l (i.val+1))
  have hu : U.Nonempty := by
    refine ⟨⟨m-1,by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    change b ≤ running l (m-1+1)
    rwa [Nat.sub_add_cancel hm, running_end]
  let i := U.min' hu
  have hi := (Finset.mem_filter.mp (U.min'_mem hu)).2
  have hiff (k : Fin m) : b ≤ running l (k.val+1) ↔ i.val ≤ k.val := by
    constructor
    · intro hk
      exact Finset.min'_le U _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)
    · intro hk
      exact hi.trans (running_mono hl (Nat.succ_le_succ hk))
  let F := fun r => marginal s (max r i.val)
  have step (k : Fin m) : (if b ≤ running l (k.val+1) then s k - marginal s (k.val+1) else 0)
      = -(F (k.val+1)-F k.val) := by
    unfold F
    split
    · rename_i h
      have h₁ := (hiff k).mp h
      rw [max_eq_left h₁,max_eq_left (h₁.trans (Nat.le_succ _)),marginal_at,neg_sub]
    · rename_i h
      have h₁ := lt_of_not_ge (mt (hiff k).mpr h)
      rw [max_eq_right h₁.le,max_eq_right (show k.val+1 ≤ i.val from h₁),sub_self,neg_zero]
  refine ⟨i,?_⟩
  rw [Finset.sum_congr rfl (fun k _ => step k),Finset.sum_neg_distrib,increments]
  simp only [F,max_eq_left i.isLt.le,max_eq_right (Nat.zero_le i.val),marginal_end,
    marginal_at,zero_sub,neg_neg]

variable {I J : Type} [Fintype I] [Fintype J] {S : Schedule I J m}

theorem Valid.retained (h : S.Valid) (i : I) (j : J) (k : Fin S.pieces.width) :
    ∃ t, S.pieces.common.slope i j k = S.rate i j t := by
  have hu : 0 < S.pieces.cut j (k.val+1) := by
    rw [Pieces.cut]
    split
    · exact (h.pieces_valid.break_valid j ((S.pieces.breaks j).orderEmbOfFin_mem rfl _)).1
    · exact h.positive
  have hb : S.pieces.cut j (k.val+1) ≤ ∑ t, S.len i j t := by
    rw [h.capacity]
    exact (h.pieces_valid.cut_bounds j _).2
  obtain ⟨t,ht⟩ := retained_rate (h.lengths i j) (S.rate i j) hu hb
  refine ⟨t,?_⟩
  exact (zero_add _).trans ht

end SplcMarket.Schedule

#print axioms SplcMarket.Schedule.retained_rate
#print axioms SplcMarket.Schedule.Valid.retained
