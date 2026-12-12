import DyadicMoments

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace DyadicMeans

private def upperCode (n : ℕ) : Code (n + 1) :=
  fun j => if j.val < n then x j.val
    else if j.val = n then (n : ℝ) + 4 / 3
    else (n : ℝ) + 4

private theorem bound_sum (n : ℕ) (f g : ℕ → ℝ) (hs : Summable f)
    (h0 : ∑ i ∈ Finset.range n, f i = 0)
    (h1 : f n ≤ w (n+1)/9)
    (h2 : f (n+1) ≤ 4*w (n+2)/9)
    (hg : HasSum g (2*w (n+2))) (hle : ∀ i : ℕ, f (i+(n+2)) ≤ g i) :
    ∑' i, f i ≤ target (n+1) := by
  have ht : Summable (fun i => f (i+(n+2))) :=
    (summable_nat_add_iff (f := f) (n+2)).mpr hs
  have htail := ht.tsum_le_tsum hle hg.summable
  rw [hg.tsum_eq] at htail
  rw [← hs.sum_add_tsum_nat_add (n+2), Finset.sum_range_succ, Finset.sum_range_succ, h0]
  unfold target
  linarith only [h1, h2, htail, w_succ (n+1)]

set_option maxHeartbeats 320000 in
theorem upper {k m : ℕ} {p : ℕ → ℝ} (ht : Tail k p)
    (hp : ∀ i, 0 < p i) (hk : 2 ≤ k) (hm : k ≤ m) :
    ∃ a : Code m, cost p a ≤ target m := by
  cases m with
  | zero => omega
  | succ n =>
    let a : Code (n + 1) := upperCode n
    refine ⟨a, ?_⟩
    have hcenter : a ⟨n, by omega⟩ = (n : ℝ) + 4 / 3 := by
      simp [a, upperCode]
    have hlast : a ⟨n + 1, by omega⟩ = (n : ℝ) + 4 := by
      simp [a, upperCode, show ¬n + 1 < n by omega]
    have hprefix : ∑ i ∈ Finset.range n, p i * nearest a i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : i < n := Finset.mem_range.mp hi
      have hz : nearest a i = 0 := by
        apply le_antisymm _ (nearest_nonneg a i)
        simpa [a, upperCode, hi'] using nearest_le a i ⟨i, by omega⟩
      rw [hz, mul_zero]
    have hleft : p n * nearest a n ≤ w (n + 1) / 9 := by
      calc
        p n * nearest a n ≤ p n * (x n - a ⟨n, by omega⟩)^2 :=
          mul_le_mul_of_nonneg_left (nearest_le a n ⟨n, by omega⟩)
            (le_of_lt (hp n))
        _ = w (n + 1) / 9 := by
          rw [ht n (by omega), hcenter]
          unfold x
          ring
    have hright : p (n + 1) * nearest a (n + 1) ≤ 4 * w (n + 2) / 9 := by
      calc
        p (n + 1) * nearest a (n + 1) ≤
            p (n + 1) * (x (n + 1) - a ⟨n, by omega⟩)^2 :=
          mul_le_mul_of_nonneg_left (nearest_le a (n + 1) ⟨n, by omega⟩)
            (le_of_lt (hp (n + 1)))
        _ = 4 * w (n + 2) / 9 := by
          rw [ht (n + 1) (by omega), hcenter]
          simp only [x, Nat.cast_add, Nat.cast_one]
          ring
    have hmoment : HasSum
        (fun i : ℕ => w (n + 3) * (w i * ((i : ℝ) - 1)^2))
        (2 * w (n + 2)) := by
      have hs : HasSum
          (fun i : ℕ => w (n + 3) * (w i * ((i : ℝ) - 1)^2))
          (w (n + 3) * 4) := by
        have hs' := (moments 1).mul_left (w (n + 3))
        norm_num at hs'
        exact hs'
      have hw : w (n + 3) = w (n + 2) / 2 := w_succ (n + 2)
      rw [show 2 * w (n + 2) = w (n + 3) * 4 by rw [hw]; ring]
      exact hs
    have htailPoint : ∀ i : ℕ,
        p (i + (n + 2)) * nearest a (i + (n + 2)) ≤
          w (n + 3) * (w i * ((i : ℝ) - 1)^2) := by
      intro i
      calc
        p (i + (n + 2)) * nearest a (i + (n + 2)) ≤
            p (i + (n + 2)) *
              (x (i + (n + 2)) - a ⟨n + 1, by omega⟩)^2 :=
          mul_le_mul_of_nonneg_left
            (nearest_le a (i + (n + 2)) ⟨n + 1, by omega⟩)
            (le_of_lt (hp (i + (n + 2))))
        _ = w (n + 3) * (w i * ((i : ℝ) - 1)^2) := by
          rw [ht (i + (n + 2)) (by omega), hlast]
          have hpow : w (i + (n + 2) + 1) = w (n + 3) * w i := by
            rw [show i + (n + 2) + 1 = (n+3)+i by omega]
            exact pow_add _ _ _
          have hx : x (i + (n+2)) - ((n:ℝ)+4) = (i:ℝ)-1 := by
            simp only [x, Nat.cast_add, Nat.cast_ofNat]
            ring
          rw [hx, hpow, mul_assoc]
    exact bound_sum n (fun i => p i * nearest a i)
      (fun i : ℕ => w (n + 3) * (w i * ((i : ℝ) - 1)^2))
      (sums ht hp a) hprefix hleft hright hmoment htailPoint

#print axioms upper

end DyadicMeans
