import SplcInterface

/-! Exact rational parameters of the two encodings. -/
namespace ThresholdMarket

variable (V E : Type) [Fintype V] [Fintype E]

def sparseError : ℚ := (1 / 10^40) / (Fintype.card (Person V E) : ℚ)

def repetitions (e : ℚ) := ⌈(10^70:ℚ)*e⌉₊ * Fintype.card (Person V E)^3

def repairFactor (m : ℕ) (e : ℚ) : ℚ :=
  small / (small + (1 + (Fintype.card (Person V E) : ℚ) * large) * (e / m))

theorem sparse_cast : (sparseError V E : ℝ) = precision V E := by
  simp [sparseError,precision,population,err]

theorem factor_cast (m : ℕ) (e : ℚ) :
    (repairFactor V E m e : ℝ) = shrink (population V E) ((e : ℝ) / m) := by
  simp [repairFactor,large,small,shrink,population,excess,R,c]

variable {V E}

theorem repetitions_pos [Nonempty V] {e : ℚ} (he : 0 < e) :
    0 < repetitions V E e := by
  unfold repetitions
  apply Nat.mul_pos
  · exact Nat.ceil_pos.mpr (by positivity)
  · exact pow_pos Fintype.card_pos _

theorem repetitions_bound {e : ℚ} {m : ℕ}
    (hm : 0 < m) (hr : repetitions V E e ≤ m) :
    population V E ^ 3 * ((e : ℝ) / m) ≤ 1 / 10 ^ 70 := by
  have hc : (10:ℝ)^70 * e ≤ (⌈(10^70:ℚ)*e⌉₊ : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr (Nat.le_ceil ((10^70:ℚ)*e))
    rw [Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast] at h
    exact h
  have ht : (⌈(10^70:ℚ)*e⌉₊ : ℝ) * population V E ^ 3 ≤ m := by
    have h := (Nat.cast_le (α := ℝ)).mpr hr
    rw [repetitions,Nat.cast_mul,Nat.cast_pow] at h
    exact h
  have h₀ : 0 ≤ population V E := Nat.cast_nonneg _
  have hu := (mul_le_mul_of_nonneg_right hc (pow_nonneg h₀ 3)).trans ht
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [one_mul]
  exact le_trans (le_of_eq (by ring : population V E ^ 3 * (e : ℝ) * 10 ^ 70 =
    10 ^ 70 * (e : ℝ) * population V E ^ 3)) hu

theorem count_buyers (V E C : Type) [Fintype V] [Fintype E] [Fintype C] :
    Fintype.card (Person V E × C) = (Fintype.card V + 2 * Fintype.card E) * Fintype.card C := by
  simp [Fintype.card_prod,Person,Fintype.card_sum,two_mul]

theorem count_projects (V E C : Type) [Fintype V] [Fintype E] [Fintype C] :
    Fintype.card (Good V E × C) = (2 * Fintype.card V + Fintype.card E) * Fintype.card C := by
  simp [Fintype.card_prod,Good,Fintype.card_sum,two_mul,add_assoc]

end ThresholdMarket

#print axioms ThresholdMarket.sparseError
#print axioms ThresholdMarket.repetitions
#print axioms ThresholdMarket.repairFactor
#print axioms ThresholdMarket.sparse_cast
#print axioms ThresholdMarket.factor_cast
#print axioms ThresholdMarket.repetitions_pos
#print axioms ThresholdMarket.repetitions_bound
#print axioms ThresholdMarket.count_buyers
#print axioms ThresholdMarket.count_projects
