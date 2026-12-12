import ModDivBounds

/-! A finite proof of the div-mod input, including every positive index
and any fixed positive scaling of the sequence. -/
namespace DigitTransfer
variable {t : ℕ → ℕ} {q : ℕ → ℤ} {R X d K n c : ℕ}

def prefixValue (t : ℕ → ℕ) (X : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => X * prefixValue t X n + t n

lemma expand (h : Recurrent t q d) (hb : 0 < den q X d)
    (ha : ∀ m : ℕ, 0 ≤ num t q X m d) (k : ℕ) :
    X^k * (num t q X 0 d).toNat =
      (den q X d).toNat * prefixValue t X k + (num t q X k d).toNat := by
  induction k with
  | zero => simp [prefixValue]
  | succ k ih =>
    have he : X * (num t q X k d).toNat =
        t k * (den q X d).toNat + (num t q X (k+1) d).toNat := by
      apply Int.ofNat_inj.mp
      rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg (ha k),
        Int.toNat_of_nonneg hb.le, Int.toNat_of_nonneg (ha (k+1))]
      exact shift h X k
    rw [pow_succ', Nat.mul_assoc, ih, Nat.mul_add, he, prefixValue]
    ring

lemma scaled_extract (h : Recurrent t q d) (hb : 0 < den q X d)
    (ha : ∀ m : ℕ, 0 ≤ num t q X m d)
    (hr : K * (num t q X (n+1) d).toNat < (den q X d).toNat)
    (ht : K * t n < X) :
    (K * (X * (X^n * (num t q X 0 d).toNat)) / (den q X d).toNat) % X =
      K * t n := by
  have hp : 0 < (den q X d).toNat := by omega
  rw [← Nat.mul_assoc X, ← pow_succ', expand h hb ha, Nat.mul_add,
    Nat.mul_left_comm K, Nat.add_comm, Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt hr, Nat.zero_add, prefixValue, Nat.mul_add, Nat.mul_left_comm K X,
    Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

lemma base_bound {A : ℕ} (hp : 0 < R) (hc : (A+1)*R ≤ c) (hn : 0 < n) :
    A * R^n < c^n := by
  have h : A < (A+1)^n := by
    have hh := Nat.pow_le_pow_right (show 0 < A+1 by omega) (show 1 ≤ n from hn)
    rw [pow_one] at hh
    exact Nat.lt_of_succ_le hh
  calc
    _ < (A+1)^n * R^n := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hp)
    _ = ((A+1)*R)^n := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left hc _

/-- At all sufficiently large bases, the div-mod extraction works at every positive index. -/
theorem div_mod_input (h : Recurrent t q d) (K : ℕ) :
    ∃ c₀ : ℕ, ∀ c ≥ c₀, ∀ n : ℕ, 0 < n →
      (K * (c^n * ((c^n)^n * (num t q (c^n : ℕ) 0 d).toNat)) /
        (den q (c^n : ℕ) d).toNat) % c^n = K * t n := by
  obtain ⟨R, hp, hg⟩ := growth h
  let M := weight q d
  let A := K * R + 2 * K * d * (M+1) * R^(d+1)
  refine ⟨(A+1)*R + 2*R + 2*M + 1, fun c hc n hn => ?_⟩
  let X := c^n
  have hcX : c ≤ X := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < c by omega) (show 1 ≤ n from hn)
  have hx : 0 < X := by omega
  have hw : weight q d < X := by change M < X; omega
  obtain ⟨hb, hlo, _⟩ := den_estimates h.1 hw
  have ha := num_nonneg h hp hg (show 2 * R ≤ X by omega) hb
  have hbig : A * R^n < X := base_bound hp (by omega : (A+1)*R ≤ c) hn
  apply scaled_extract h hb ha
  · have hhalf : X^d ≤ 2 * (den q X d).toNat := by
      have hj := Nat.mul_le_mul_right (X^(d-1)) (show 2 * M ≤ X by omega)
      rw [Nat.mul_assoc] at hj
      rw [show X^d = X * X^(d-1) by rw [← pow_succ', Nat.sub_add_cancel h.1]]
      change X * X^(d-1) ≤ (den q X d).toNat + M * X^(d-1) at hlo
      omega
    have htail := num_bound hp hg q (n+1) d X hx
    have he : (num t q X (n+1) d).natAbs = (num t q X (n+1) d).toNat := by
      have := ha (n+1)
      omega
    rw [he] at htail
    have hlt : X * (2 * (K * (num t q X (n+1) d).toNat)) < X * X^d := by
      calc
        _ = 2 * K * (X * (num t q X (n+1) d).toNat) := by ring
        _ ≤ 2 * K * (d * ((M+1) * R ^ (n+1+d)) * X ^ d) := Nat.mul_le_mul_left _ htail
        _ = (2 * K * d * (M+1) * R^(d+1)) * R^n * X^d := by
          rw [show n+1+d = d+1+n by omega, pow_add]
          ring
        _ ≤ A * R^n * X^d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.le_add_left _ _))
        _ < X * X^d := Nat.mul_lt_mul_of_pos_right hbig (Nat.pow_pos hx)
    have := Nat.lt_of_mul_lt_mul_left hlt
    change K * (num t q X (n+1) d).toNat < (den q X d).toNat
    omega
  · apply lt_of_le_of_lt _ hbig
    have hu := Nat.mul_le_mul_left K (hg n)
    rw [pow_succ', ← Nat.mul_assoc] at hu
    exact hu.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

end DigitTransfer
