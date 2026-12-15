import ToeplitzLayer

/-! The integer left transformation supplied by a cyclic sign matrix. -/
namespace ToeplitzBits.Layers
open Finset

variable {n h t W : ℕ}

/-- Subtracting one in each entry of the transpose clears the
rank-one defect in the sign matrix's Gram matrix. -/
theorem gram_extract {q : ℤ} (G : Fin n → Fin n → ℤ)
    (sums : ∀ k, ∑ j, G j k = -1)
    (gram : ∀ i k, ∑ j, G j i * G j k = (if i = k then q else 0) - 1)
    (m : ℕ) (x d : Fin n → ℤ)
    (rep : ∀ j, 2^m * x j = ∑ k, G j k * d k) (i : Fin n) :
    2^m * (∑ j, (G j i - 1) * x j) = q * d i := by
  have orth (k : Fin n) : ∑ j, (G j i - 1) * G j k = if i = k then q else 0 := by
    simp_rw [sub_mul, one_mul, sum_sub_distrib, gram, sums]
    ring
  calc
    _ = ∑ j, (G j i - 1) * (2^m * x j) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = ∑ k, (∑ j, (G j i - 1) * G j k) * d k := by
      simp_rw [rep, mul_sum, sum_mul, mul_assoc]
      rw [sum_comm]
    _ = _ := by simp [orth,ite_mul]

/-- Read t copies of a sign transform on the selected rows. -/
def decoder (G : Fin n → Fin n → ℤ) (row : Fin t → Fin n → Fin h) :
    Fin t × Fin n → Fin h → ℤ :=
  fun a j => ∑ k, if row a.1 k = j then G k a.2 - 1 else 0

theorem decode {u : ℤ → Bool} (G : Fin n → Fin n → ℤ) (row : Fin t → Fin n → Fin h)
    (c : Fin W) (b : Fin t) (i : Fin n) :
    extract u (decoder G row) c (b,i) =
    ∑ k, (G k i - 1) * readColumn u c (row b k) := by
  simp only [extract, decoder, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- Conditional on the cyclic representation and layer independence,
the packed tape has at least one bit of entropy per selected column. -/
theorem packed_entropy {S : Finset (Fin W)} {lev : Fin W → ℕ}
    {D : Fin W → Fin t × Fin n → ℤ} {u : ℤ → Bool} {q : ℤ}
    (G : Fin n → Fin n → ℤ) (row : Fin t → Fin n → Fin h) (hq : q ≠ 0)
    (sums : ∀ k, ∑ j, G j k = -1)
    (gram : ∀ i k, ∑ j, G j i * G j k = (if i = k then q else 0) - 1)
    (hD : Independent S lev D)
    (rep : ∀ c ∈ S, ∀ b j, 2^lev c * readColumn u c (row b j) =
      ∑ k, G j k * D c (b,k)) :
    (∀ x, (fiber (response h W u) x).card ≤ 2^(W - S.card)) ∧
    (S.card : ℝ) ≤ entropy (response h W u) := by
  apply entropy_bound (decoder G row) hq hD
  rintro c hc ⟨b,i⟩
  rw [decode]
  exact gram_extract G sums gram (lev c) (fun j => readColumn u c (row b j))
    (fun k => D c (b,k)) (rep c hc b) i

end ToeplitzBits.Layers

#print axioms ToeplitzBits.Layers.gram_extract
#print axioms ToeplitzBits.Layers.decoder
#print axioms ToeplitzBits.Layers.decode
#print axioms ToeplitzBits.Layers.packed_entropy
