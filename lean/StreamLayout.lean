import StreamGrowth
import StreamTail

/-! Uniform choices of the cuts and window length. -/
namespace BinomialRows.Stream

def multiplier (p d : ℕ) := 8 * gapSize p * (d+1)
def blockSize (p d ℓ : ℕ) := 2 * width d ℓ * gapSize p

structure Layout (p d n r ℓ : ℕ) : Prop where
  positive : 0 < n
  order : 1 ≤ d
  bits : n+1 ≤ 2^r
  span : 0 < ℓ
  within : ℓ ≤ n
  size : n ≤ multiplier p d * r * ℓ
  power : n^d ≤ ℓ^(d+1)
  cuts : r * blockSize p d ℓ ≤ n
  slots : n / width d ℓ ≤ 4 * gapSize p * r

theorem layout_exists {p d n : ℕ} (hd : 1 ≤ d) (hn : cutoff (multiplier p d) (d+1) ≤ n) :
    ∃ ℓ, Layout p d n (n.log2+1) ℓ := by
  let r := n.log2+1
  let q := 4 * gapSize p * (d+1) * r
  let ℓ := n/q
  have he : multiplier p d*r = 2*q := by unfold q multiplier; ring
  have hq : 0 < q := by unfold q gapSize r; positivity
  have hpow : (multiplier p d * r)^(d+1) ≤ n := bit_scale hn
  have hq' : 2*q ≤ n := he ▸ (Nat.le_self_pow (Nat.succ_ne_zero d) _).trans hpow
  have hp : 0 < n := (cutoff_pos _ _).trans_le hn
  have hl : 0 < ℓ := Nat.div_pos (by omega : q ≤ n) hq
  have hw : 0 < width d ℓ := by unfold width; positivity
  have hs : n ≤ multiplier p d * r * ℓ := by
    have ht : n < (ℓ+1)*q := Nat.lt_mul_of_div_lt (Nat.lt_succ_self ℓ) hq
    rw [he, Nat.mul_comm (2*q), ← Nat.mul_assoc]
    exact ht.le.trans (Nat.mul_le_mul_right q (by omega))
  refine ⟨ℓ,hp,hd,(Nat.log2_lt hp.ne').mp (Nat.lt_succ_self _),hl,
    Nat.div_le_self _ _,hs,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = n^(d+1) := (Nat.pow_succ _ _).symm
      _ ≤ (multiplier p d*r*ℓ)^(d+1) := Nat.pow_le_pow_left hs _
      _ = ℓ^(d+1)*(multiplier p d*r)^(d+1) := by rw [Nat.mul_pow,mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hpow
  · calc
      _ = ℓ*q := by unfold blockSize width q; ring
      _ ≤ n := Nat.div_mul_le_self _ _
  · apply Nat.le_of_mul_le_mul_right _ hw
    calc
      _ ≤ n := Nat.div_mul_le_self _ _
      _ ≤ multiplier p d*r*ℓ := hs
      _ = _ := by unfold multiplier width; ring

end BinomialRows.Stream

#print axioms BinomialRows.Stream.multiplier
#print axioms BinomialRows.Stream.blockSize
#print axioms BinomialRows.Stream.Layout
#print axioms BinomialRows.Stream.layout_exists
