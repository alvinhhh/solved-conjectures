import NormBalance
import NormNear
import NormFirst

/-! A relation with the smallest generator bounds every sufficiently late gap. -/
namespace InfinityGap
open Finset
variable {ι : Type*} [Fintype ι] {w : ι → ℕ} {a c d p q x : ℕ}

/-- A sufficient lower bound on the smaller of the two lengths. -/
def lengthBound (a c : ℕ) (w : ι → ℕ) :=
  let W := size w
  let B := W * W
  a*a + W + B + (B+1)*c

theorem gap_bound (ha : 0 < a) (hw : ∀ i, a < w i) (hc : 0 < c) (v : ι → ℕ)
    (hv : mass w v = a*c) (h : Adjacent a w x p q) (hp : lengthBound a c w ≤ p) :
    q ≤ p+c := by
  let W := size w
  let B := W * W
  change a*a + W + B + (B+1)*c ≤ p at hp
  have small : ∃ r : ℕ, p < r ∧ r ≤ p+c ∧ HasLength a w x r := by
    by_cases hbig : (a + size w)*p ≤ x + B
    · exact near ha hw hc v hv (by omega) hbig h.2.1
    obtain ⟨r, z, hr, hr', he⟩ := first ha hw hc v hv (by omega) h.1 h.2.2.1
    have hW (i : ι) : w i ≤ W :=
      single_le_sum (f := w) (fun j _ => Nat.zero_le _) (mem_univ i)
    have hz : mass w z ≤ size w * (p-W) := by
      have ar := Nat.mul_le_mul_left a hr.le
      rw [Nat.add_mul] at hbig
      rw [Nat.mul_sub]
      change mass w z ≤ size w * p - B
      omega
    obtain ⟨y, hy, hy'⟩ := balance (fun i => ha.trans (hw i)) hW z hz
    exact ⟨r, hr, hr', r, y, by rw [hy, he], le_rfl,
      fun i => (hy' i).trans hr.le, .inl rfl⟩
  obtain ⟨r, hr, hr', hlen⟩ := small
  exact (Nat.le_of_not_gt fun hlt => h.2.2.2 r hr hlt hlen).trans hr'

theorem eventual (ha : 0 < a) (hw : ∀ i, a < w i) (hc : 0 < c) (v : ι → ℕ)
    (hv : mass w v = a*c) (hx : (a + size w) * lengthBound a c w ≤ x)
    (h : Gap a w x d) : 0 < d ∧ d ≤ c := by
  obtain ⟨p, hadj⟩ := h
  obtain ⟨u, z, he, hu, hz, _⟩ := hadj.2.1
  have hm := Nat.add_le_add (Nat.mul_le_mul_left a hu) (mass_le (w := w) hz)
  rw [he, ← Nat.add_mul] at hm
  have hp := Nat.le_of_mul_le_mul_left (hx.trans hm) (by omega : 0 < a + size w)
  have bound := gap_bound ha hw hc v hv hadj hp
  have := hadj.1
  omega

end InfinityGap
