import WeightedCapacity
import WeightedDegree
import WeightedProduct
import WeightedTail

/-! An exact estimate using the multiplicity of each block and a bound
on the number of high cells across all samples and blocks. -/
namespace BinomialRows.Weighted

open Finset

def upper_degree (d : ℕ) := (d+1)*(d+2)/2
def lower_degree (d : ℕ) := d*(d-1)/2

def loss (d p A K u : ℕ) :=
  (K * 2 ^ ((d+2)*(u+3)) * A ^ upper_degree d) ^ p

def LocalBound {ι : Type*} [Fintype ι] (m h : ℕ → ι → ℕ)
    (r n d p ℓ K : ℕ) : Prop :=
  ∀ b, b < r → ∀ i,
    (ℓ ^ upper_degree d) ^ p * m b i ≤
      Fintype.card ι * (K * n ^ lower_degree d) ^ p * 2 ^ ((d+2)*p*h b i)

theorem estimate {ι : Type*} [Fintype ι] [Nonempty ι] (m h : ℕ → ι → ℕ)
    {r n d p ℓ K u : ℕ} (q k S A : ℕ)
    (hn : 0 < n) (hr : n+1 ≤ 2^r) (hsize : n ≤ A*ℓ)
    (hm : LocalBound m h r n d p ℓ K) (ht : HighTail r u h)
    (hpath : Fintype.card ι ^ (Fintype.card ι * r) ≤
      S ^ (Fintype.card ι * r) * capacity q k n ^ Fintype.card ι *
        (∏ b ∈ range r, ∏ i, m b i)) :
    n ^ ((2*d+1)*p) ≤ 2 ^ profile_degree q k * S * loss d p A K u := by
  have hr' : 0 < r := by
    by_contra! hx
    rw [show r = 0 by omega, Nat.pow_zero] at hr
    omega
  have hprod := product_bound m h r ((ℓ ^ upper_degree d) ^ p)
    ((K * n ^ lower_degree d) ^ p) ((d+2)*p) (u+3) hm (tail_sum hr' h ht)
  have h := absorb hr' (capacity_bound q k n r hr) (scale Fintype.card_pos hpath hprod)
  have hpow : (K * n ^ lower_degree d) ^ p * 2 ^ ((d+2)*p*(u+3)) =
      (K * 2 ^ ((d+2)*(u+3)) * n ^ lower_degree d) ^ p := by
    rw [show (d+2)*p*(u+3) = (d+2)*(u+3)*p by ac_rfl, Nat.pow_mul 2 _ p, ← Nat.mul_pow]
    congr 1
    ac_rfl
  rw [hpow] at h
  exact degree (E := upper_degree d) (D := lower_degree d) hn hsize (triangular_gap d) h

end BinomialRows.Weighted
