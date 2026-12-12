import PowerEstimate
import PowerLinks
import PowerStream

/-! Distinct factors of a binary Fibonacci construction. -/
namespace RationalPower

private theorem lower_periods {w : Bits} {n m K : ℕ} (hm : 2 ≤ m)
    (hf : 2*p m K ≤ n) (hs : block w 0 (2*p m K) = fibWord m K ++ fibWord m K)
    (r : ℕ) (hle : r+2 ≤ K) :
    (∑ i ∈ Finset.range r, J (p m (i+1)) (p m (i+2)-2)) ≤
      (below w n (p m (r+1))).card := by
  induction r with
  | zero => rw [Finset.sum_range_zero]; exact Nat.zero_le _
  | succ r ih =>
    have hp := (pair_patches hm (j := r+1) (by omega) hle hf hs).1
    rw [Finset.sum_range_succ]
    exact (Nat.add_le_add_right (ih (by omega)) _).trans (gain hp (increasing hm (r+1)))

/-- Equation (2) with denominators cleared. The first n entries are the finite witness. -/
theorem construction {n m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) (hf : 3*p m (r+2) ≤ n) :
    let L := p m (r+2)
    let P := p m (r+1)
    ∃ w : Bits, 2*n*L + 3*P^2 + L + P + m ≤ 2*rp w n + 3*L^2 + 4*L*P + m^2 := by
  dsimp only
  obtain ⟨w,hs,hw⟩ := repeated hm hf ones_block
  have fit : 2*p m (r+2) ≤ n := by omega
  have ha := lower_periods hm fit hs r le_rfl
  have hb := gain (pair_patches hm hr le_rfl fit hs).2 (increasing hm (r+1))
  rw [show r+1+1 = r+2 by omega] at hb
  have hc := gain hw (by omega : p m (r+2) < n+1)
  have hsum := total_gain hm hr hf
  dsimp only at hsum
  refine ⟨w, ?_⟩
  unfold rp
  omega

theorem short_construction {n : ℕ} (hn : 9 ≤ n) :
    ∃ w : Bits, 3*n ≤ rp w n + 18 := by
  have hp : p 3 1 = 3 := p_one (by decide)
  obtain ⟨w,_,hw⟩ := repeated (m := 3) (K := 1) (by decide) (n := n)
    (by rw [hp]; omega) ones_block
  rw [hp] at hw
  have g := gain hw (by omega : 3 < n+1)
  have h := count_indices 3 (n-2*3)
  dsimp only at h
  rw [min_eq_left (by omega : 3 ≤ n-2*3+1)] at h
  refine ⟨w, ?_⟩
  unfold rp
  omega

end RationalPower
