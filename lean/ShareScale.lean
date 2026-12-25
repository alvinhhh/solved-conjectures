import ShareMarks

/-! An additive market with one scale for the original utilities
and a second, bounded contribution that fixes every maximizing partition. -/
namespace PairShares

def scaled (k : ℕ) : Market := fun i g => k * base i g + marks i g

theorem value_scale (k : ℕ) (i : Person) (p : Partition) (r : Person) :
    value (scaled k i) p r = k * value (base i) p r + value (marks i) p r := by
  simp only [value, scaled, Nat.add_mul, Nat.mul_assoc, Finset.mul_sum, Finset.sum_add_distrib]

theorem value_total (u : Row) (x : Partition) :
    value u x 0 + value u x 1 + value u x 2 = ∑ g, u g := by
  simp only [value, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  rcases three_cases (x g) with h | h | h <;> simp [h, inBundle]

theorem value_bound (u : Row) (x : Partition) (r : Person) :
    value u x r ≤ ∑ g, u g := by
  rw [← value_total u x]
  rcases three_cases r with rfl | rfl | rfl <;> omega

theorem mark_total (i : Person) : ∑ g, marks i g = 1536 := by
  rw [sum_items]
  rcases three_cases i with rfl | rfl | rfl <;> rfl

theorem intended_share (k : ℕ) (i r : Person) :
    value (scaled k i) (intended i) r = 31*k+512 := by
  have h : value (base i) (intended i) r = 31 ∧
      value (marks i) (intended i) r = 512 := by
    simp only [value, sum_items]
    rcases three_cases i with rfl | rfl | rfl <;>
      rcases three_cases r with rfl | rfl | rfl <;> decide
  rw [value_scale, h.1, h.2, Nat.mul_comm k]

theorem common_total (k : ℕ) (i : Person) :
    ∑ g, scaled k i g = 3 * (31*k+512) := by
  rw [← value_total _ (intended i)]
  simp only [intended_share]
  omega

theorem mms (k : ℕ) (i : Person) :
    Maximin (scaled k i) (intended i) (31*k+512) := by
  refine ⟨fun r => (intended_share k i r).ge, ?_⟩
  intro q
  have ht := value_total (scaled k i) q
  rw [common_total] at ht
  by_cases h0 : value (scaled k i) q 0 ≤ 31*k+512
  · exact ⟨0,h0⟩
  by_cases h1 : value (scaled k i) q 1 ≤ 31*k+512
  · exact ⟨1,h1⟩
  exact ⟨2, by omega⟩

private theorem separate_scales {k a b : ℕ} (hk : 1536 < k) (hb : b ≤ 1536)
    (he : k * a + b = 31*k+512) : b = 512 := by
  rcases lt_trichotomy a 31 with h | h | h
  · have h' := Nat.mul_le_mul_left k (show a ≤ 30 by omega)
    omega
  · subst a
    omega
  · have h' := Nat.mul_le_mul_left k (show 32 ≤ a by omega)
    omega

theorem forced {k : ℕ} (hk : 1536 < k) (i : Person) (q : Partition)
    (hq : ∀ r, 31*k+512 ≤ value (scaled k i) q r) (g t : Item)
    (hgt : intended i g = intended i t) : q g = q t := by
  refine mark_rigidity i q (fun r => ?_) g t hgt
  have he : value (scaled k i) q r = 31*k+512 := by
    have ht := value_total (scaled k i) q
    rw [common_total] at ht
    have h0 := hq 0
    have h1 := hq 1
    have h2 := hq 2
    rcases three_cases r with rfl | rfl | rfl <;> omega
  rw [value_scale] at he
  exact separate_scales hk ((value_bound _ _ _).trans_eq (mark_total i)) he

end PairShares

#print axioms PairShares.scaled
#print axioms PairShares.value_scale
#print axioms PairShares.value_total
#print axioms PairShares.value_bound
#print axioms PairShares.mark_total
#print axioms PairShares.intended_share
#print axioms PairShares.common_total
#print axioms PairShares.mms
#print axioms PairShares.forced
