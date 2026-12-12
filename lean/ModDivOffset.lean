import ModDivAnswer

/-! The mod-div representation with the classical additive correction. -/
namespace DigitTransfer

private lemma offset_digit {U B X D E M t z : ℕ}
    (hB : 0 < B) (hX : 2 ≤ X) (hD : D = X * E)
    (lo : X * D ≤ B + M * D) (hi : B ≤ X * D + M * D)
    (hM : 4 * M ≤ X) (htz : M * t ≤ z) (hz : 8 * z ≤ X)
    (ht : (X * U / B) % X = t) (htwo : (2 * (X * U) / B) % X = 2 * t) :
    ((U + E * z) % B) / D = t := by
  obtain ⟨hl, hu, hs⟩ := scaled_digit hB (by decide : 0 < 2) hX ht htwo
  have lower : t * D ≤ U % B + E * z := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < X by omega)
    calc
      X * (t * D) = t * (X * D) := by ring
      _ ≤ t * (B + M * D) := Nat.mul_le_mul_left _ lo
      _ = t * B + M * t * D := by ring
      _ ≤ X * (U % B) + z * D := Nat.add_le_add hl (Nat.mul_le_mul_right _ htz)
      _ = X * (U % B + E * z) := by rw [hD]; ring
  have budget : (2 * t + 1) * M + 2 * z ≤ X := by
    rw [show (2 * t + 1) * M = 2 * (M * t) + M by ring]
    omega
  have upper : U % B + E * z < (t + 1) * D := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * X)
    calc
      2 * X * (U % B + E * z) = 2 * (X * (U % B)) + 2 * z * D := by rw [hD]; ring
      _ < (2 * t + 1) * B + 2 * z * D := Nat.add_lt_add_right hu _
      _ ≤ (2 * t + 1) * (X * D + M * D) + 2 * z * D :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hi) (Nat.le_refl _)
      _ = (2 * t + 1) * (X * D) + ((2 * t + 1) * M + 2 * z) * D := by ring
      _ ≤ (2 * t + 1) * (X * D) + X * D :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ budget) _
      _ = 2 * X * ((t + 1) * D) := by ring
  have nowrap : (t + 1) * D ≤ B := by
    have hb := Nat.mul_le_mul_right D (show t + 1 + M ≤ X by omega)
    rw [Nat.add_mul] at hb
    omega
  rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (upper.trans_le nowrap)]
  exact Nat.div_eq_of_lt_le lower upper

private lemma offset_bounds {M R c n v : ℕ} (hp : 0 < R) (hv : v ≤ R^(n+1))
    (hc : ((M*R+1)*R)^2 ≤ c) (hc8 : 8 ≤ c) (hn : 2 ≤ n) :
    M * v ≤ c^((n+1)/2) ∧ 8 * c^((n+1)/2) ≤ c^n := by
  let k := (n+1)/2
  have hk : n ≤ 2*k := by dsimp [k]; omega
  constructor
  · calc
      M * v ≤ M * R^(n+1) := Nat.mul_le_mul_left _ hv
      _ = M * R * R^n := by rw [pow_succ', Nat.mul_assoc]
      _ ≤ M * R * R^(2*k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hk)
      _ ≤ ((M*R+1)*R)^(2*k) := Nat.le_of_lt (base_bound hp (Nat.le_refl _) (by omega))
      _ = (((M*R+1)*R)^2)^k := pow_mul _ _ _
      _ ≤ c^k := Nat.pow_le_pow_left hc _
  · calc
      8 * c^k ≤ c * c^k := Nat.mul_le_mul_right _ hc8
      _ = c^(k+1) := (pow_succ' _ _).symm
      _ ≤ c^n := Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)

/-- For order at least two the additive correction recovers every term
starting at index two, with a single threshold on the base. -/
theorem classical_offset {t : ℕ → ℕ} {q : ℕ → ℤ} {d : ℕ} (h : Recurrent t q d) (hd : 2 ≤ d) :
    ∃ c₀ : ℕ, 2 ≤ c₀ ∧ ∀ c ≥ c₀, ∀ n : ℕ, 2 ≤ n →
      (let X := (c : ℤ)^n
       let B := den q X d
       let P := num t q X 0 d
       0 < B ∧ 0 ≤ P ∧ ((X^n * P + X^(d-2)*(c:ℤ)^((n+1)/2)) % B) / X^(d-1) = (t n : ℤ)) := by
  let M := weight q d
  obtain ⟨R, hp, hg⟩ := growth h
  obtain ⟨a, ha⟩ := div_mod_input h 1
  obtain ⟨b, hb⟩ := div_mod_input h 2
  refine ⟨a+b+4*M+2*R+((M*R+1)*R)^2+8, by omega, fun c hc n hn => ?_⟩
  let X := c^n
  have hcX : c ≤ X := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < c by omega) (show 1 ≤ n by omega)
  have hw : weight q d < X := by change M < X; omega
  obtain ⟨hB, hlo, hhi⟩ := den_estimates h.1 hw
  have hP := num_nonneg h hp hg (show 2*R ≤ X by omega) hB 0
  have ht := ha c (by omega) n (by omega)
  rw [one_mul, one_mul] at ht
  have htwo := hb c (by omega) n (by omega)
  obtain ⟨htz, hz⟩ := offset_bounds hp (hg n) (by omega : ((M*R+1)*R)^2 ≤ c)
    (by omega) hn
  have hD : X^(d-1) = X * X^(d-2) := by
    rw [← pow_succ', show d-2+1 = d-1 by omega]
  let U := X^n * (num t q X 0 d).toNat
  have he := offset_digit (U := U) (t := t n) (by omega : 0 < (den q X d).toNat)
    (by omega : 2 ≤ X) hD hlo hhi (by omega : 4*M ≤ X) htz hz ht htwo
  simp only [← Int.natCast_pow]
  refine ⟨hB, hP, ?_⟩
  have hi := congrArg (Nat.cast : ℕ → ℤ) he
  dsimp only [U] at hi
  simp only [Int.natCast_ediv, Int.natCast_emod, Int.natCast_mul, Int.natCast_add,
    Int.toNat_of_nonneg hP, Int.toNat_of_nonneg hB.le] at hi
  exact hi

end DigitTransfer
