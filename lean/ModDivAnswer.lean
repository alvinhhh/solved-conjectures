import ModDivTransfer
import ModDivExtract
import ModDivIntegral

/-! The mod-div representation with a pure power as the final divisor. -/
namespace DigitTransfer

/-- Use only the coefficients and the first d terms to compute the two fixed
polynomials. The common factor X + 2M replaces any additive correction. -/
def FormulaAt (t : ℕ → ℕ) (q : ℕ → ℤ) (d c n : ℕ) : Prop :=
  let X := (c : ℤ)^n
  let B := den q X d
  let P := num t q X 0 d
  let L := 2 * (weight q d : ℤ)
  0 < B ∧ 0 ≤ P ∧ ((X + L) * (X^n * P) % ((X + L) * B)) / X^d = (t n : ℤ)

/-- The div-mod theorem is used twice, once with the original sequence
and once with the fixed multiplier 4M + 1. -/
theorem improved {t : ℕ → ℕ} {q : ℕ → ℤ} {d : ℕ} (h : Recurrent t q d) :
    ∃ c₀ : ℕ, 2 ≤ c₀ ∧ ∀ c ≥ c₀, ∀ n : ℕ, 0 < n → FormulaAt t q d c n := by
  let M := weight q d
  let K := 4 * M + 1
  obtain ⟨R, hp, hg⟩ := growth h
  obtain ⟨a, ha⟩ := div_mod_input h 1
  obtain ⟨b, hb⟩ := div_mod_input h K
  refine ⟨a+b+K+2*R+2, by omega, fun c hc n hn => ?_⟩
  let X := c^n
  have hX : c ≤ X := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < c by omega) (show 1 ≤ n from hn)
  have hK : 4 * M + 1 ≤ X := by change K ≤ X; omega
  have hM : weight q d < X := by change M < X; omega
  obtain ⟨hB, hlo, hhi⟩ := den_estimates h.1 hM
  have hP := num_nonneg h hp hg (show 2*R ≤ X by omega) hB 0
  have ht := ha c (by omega) n hn
  rw [one_mul, one_mul] at ht
  have hkt := hb c (by omega) n hn
  let U := X^n * (num t q X 0 d).toNat
  have he := mod_div (U := U) (t := t n) (by omega : 0 < (den q X d).toNat)
    hK hlo hhi ht hkt
  rw [← pow_succ', Nat.sub_add_cancel h.1] at he
  unfold FormulaAt
  simp only [← Int.natCast_pow]
  refine ⟨hB, hP, ?_⟩
  have hi := congrArg (Nat.cast : ℕ → ℤ) he
  dsimp only [U, M] at hi
  simp only [Int.natCast_ediv, Int.natCast_emod, Int.natCast_mul, Int.natCast_add,
    Int.toNat_of_nonneg hP, Int.toNat_of_nonneg hB.le, Nat.cast_ofNat] at hi
  exact hi

/-- In particular this works for every natural sequence recurrent over a
characteristic-zero field, without an integrality hypothesis on that recurrence. -/
theorem representation {K : Type*} [Field K] [CharZero K] {t : ℕ → ℕ} {r : ℕ}
    (a : Fin r → K)
    (h : ∀ m : ℕ, (t (m+r) : K) = ∑ i : Fin r, a i * (t (m+i.val) : K)) :
    ∃ (d : ℕ) (q : ℕ → ℤ), Recurrent t q d ∧
      ∃ c₀ : ℕ, 2 ≤ c₀ ∧ ∀ c ≥ c₀, ∀ n : ℕ, 0 < n → FormulaAt t q d c n := by
  obtain ⟨d, q, hr⟩ := integer_recurrence a h
  exact ⟨d, q, hr, improved hr⟩

end DigitTransfer
