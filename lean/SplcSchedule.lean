import SplcParsed

/-! Convert the original buyer-specific lengths and decreasing slopes
to nonnegative slope drops. No common partition is assumed. -/
namespace SplcMarket

structure Schedule (I J : Type) (m : ℕ) where
  B : ℚ
  budget : I → ℚ
  len : I → J → Fin m → ℚ
  rate : I → J → Fin m → ℚ

namespace Schedule

variable {I J : Type} {m : ℕ}

def running (l : Fin m → ℚ) (s : ℕ) := ∑ k : Fin m with k.val < s, l k

theorem running_zero (l : Fin m → ℚ) : running l 0 = 0 := by simp [running]

theorem running_end (l : Fin m → ℚ) : running l m = ∑ k, l k := by
  unfold running
  rw [Finset.filter_true_of_mem (fun i _ => i.isLt)]

theorem running_step (l : Fin m → ℚ) (t : Fin m) :
    running l (t.val+1) = l t + running l t.val := by
  have hs : (Finset.univ.filter fun k : Fin m => k.val < t.val+1) =
      insert t (Finset.univ.filter fun k : Fin m => k.val < t.val) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  rw [running,hs,Finset.sum_insert (by simp),running]

theorem running_mono {l : Fin m → ℚ} (hl : ∀ k, 0 ≤ l k) : Monotone (running l) := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hab⟩
  · exact fun k _ _ => hl k

def marginal (s : Fin m → ℚ) (r : ℕ) : ℚ :=
  if h : r < m then s ⟨r,h⟩ else 0

theorem marginal_at (s : Fin m → ℚ) (k : Fin m) : marginal s k.val = s k := by
  rw [marginal,dite_eq_left k.isLt]

theorem marginal_end (s : Fin m → ℚ) : marginal s m = 0 := by simp [marginal]

variable [Fintype I] (S : Schedule I J m)

structure Valid : Prop where
  positive : 0 < S.B
  budgets : ∀ i, 0 < S.budget i
  total : ∑ i, S.budget i = S.B
  lengths : ∀ i j k, 0 ≤ S.len i j k
  capacity : ∀ i j, ∑ k, S.len i j k = S.B
  slopes : ∀ i j k, 0 ≤ S.rate i j k
  ordered : ∀ i j, Antitone (S.rate i j)

def pieces : Pieces I J (Fin m) where
  B := S.B
  budget := S.budget
  base _ _ := 0
  stop i j t := running (S.len i j) (t.val+1)
  drop i j t := S.rate i j t - marginal (S.rate i j) (t.val+1)

variable {S}

theorem Valid.pieces_valid (h : S.Valid) : S.pieces.Valid where
  positive := h.positive
  budgets := h.budgets
  total := h.total
  tail _ _ := le_rfl
  endpoint i j t := by
    have hs := running_mono (h.lengths i j)
    have he := (running_end (S.len i j)).trans (h.capacity i j)
    exact ⟨(running_zero (S.len i j)).symm.le.trans (hs (Nat.zero_le _)),
      (hs t.isLt).trans_eq he⟩
  decrease i j t := by
    apply sub_nonneg.mpr
    rw [marginal]
    split
    · apply h.ordered i j
      exact Nat.le_succ _
    · apply h.slopes

end Schedule
end SplcMarket

#print axioms SplcMarket.Schedule
#print axioms SplcMarket.Schedule.running
#print axioms SplcMarket.Schedule.running_zero
#print axioms SplcMarket.Schedule.running_end
#print axioms SplcMarket.Schedule.running_step
#print axioms SplcMarket.Schedule.running_mono
#print axioms SplcMarket.Schedule.marginal
#print axioms SplcMarket.Schedule.marginal_at
#print axioms SplcMarket.Schedule.marginal_end
#print axioms SplcMarket.Schedule.Valid
#print axioms SplcMarket.Schedule.pieces
#print axioms SplcMarket.Schedule.Valid.pieces_valid
