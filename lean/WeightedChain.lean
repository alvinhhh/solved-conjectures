import WeightedMean

namespace BinomialRows.Weighted

open Finset

private theorem chain_endpoints {ι : Type*} [Fintype ι] [Nonempty ι]
    (D m : ℕ → ι → ℕ) (r S : ℕ)
    (hd : ∀ b, b ≤ r → ∀ i, 0 < D b i)
    (hm : ∀ b, b < r → ∀ i, 0 < m b i)
    (hs : ∀ b, b < r → (∑ i, (D (b+1) i : ℝ) / ((m b i : ℝ) * D b i)) ≤ (S : ℝ)) :
    Fintype.card ι ^ (Fintype.card ι * r) * (∏ i, D r i) ≤
      S ^ (Fintype.card ι * r) * (∏ i, D 0 i) * (∏ b ∈ range r, ∏ i, m b i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hprev := ih (fun b h => hd b (by omega))
      (fun b h => hm b (by omega)) (fun b h => hs b (by omega))
    have hcut := cut_product (D r) (D (r + 1)) (m r) S
      (hd r (by omega)) (hd (r + 1) le_rfl) (hm r (by omega)) (hs r (by omega))
    rw [Nat.mul_succ, pow_add, pow_add, prod_range_succ, mul_assoc]
    refine (Nat.mul_le_mul_left _ hcut).trans ?_
    rw [mul_left_comm]
    refine (Nat.mul_le_mul_left _ hprev).trans_eq ?_
    ac_rfl

theorem chain {ι : Type*} [Fintype ι] [Nonempty ι] (D m : ℕ → ι → ℕ) (r S G : ℕ)
    (hd : ∀ b, b ≤ r → ∀ i, 0 < D b i) (hm : ∀ b, b < r → ∀ i, 0 < m b i)
    (hg : ∀ i, D 0 i ≤ G)
    (hs : ∀ b, b < r → (∑ i, (D (b+1) i : ℝ) / ((m b i : ℝ) * D b i)) ≤ (S : ℝ)) :
    Fintype.card ι ^ (Fintype.card ι * r) ≤
      S ^ (Fintype.card ι * r) * G ^ Fintype.card ι * (∏ b ∈ range r, ∏ i, m b i) := by
  have hp : 1 ≤ ∏ i, D r i := prod_pos fun i _ => hd r le_rfl i
  have hG : (∏ i, D 0 i) ≤ G ^ Fintype.card ι := by
    calc
      _ ≤ ∏ _i : ι, G := prod_le_prod (fun i _ => hg i)
      _ = _ := by simp
  exact (Nat.le_mul_of_pos_right _ hp).trans ((chain_endpoints D m r S hd hm hs).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hG)))

end BinomialRows.Weighted
