import DeficitBase

/-! Compression of a deficit sequence to its first two terms. -/
namespace Deficit

private theorem mass_nonneg (v : List ℕ) : 0 ≤ mass v := by
  induction v with
  | nil => simp [mass]
  | cons y w ih =>
    simp only [mass]
    omega

/-- Tail estimate: every entry of `v` costs at least its value in `weight v - mass v`
beyond the first, so the cross products within `v` are bounded by `mass v * (weight v - mass v)`. -/
private theorem tail_bound (v : List ℕ) :
    mass v ≤ weight v ∧ (mass v)^2 ≤ squares v + 2*mass v*(weight v - mass v) := by
  induction v with
  | nil => simp [mass, weight, squares]
  | cons y w ih =>
    obtain ⟨h1, h2⟩ := ih
    have hy : (0:ℤ) ≤ (y:ℤ) := Int.natCast_nonneg y
    have hm := mass_nonneg w
    simp only [mass, weight, squares]
    constructor
    · linarith
    · nlinarith [mul_nonneg hy (sub_nonneg.mpr h1), mul_nonneg hm hm]

theorem compression {t : ℤ} (ht : 1 ≤ t) (D : ℤ) (u : List ℕ) :
    0 ≤ weight u ∧ F t D u ≤ score t D (weight u) (mass u.tail) := by
  cases u with
  | nil =>
    refine ⟨by simp [weight], le_of_eq ?_⟩
    simp only [F, score, weight, mass, squares, List.tail_nil]
    ring
  | cons x v =>
    obtain ⟨h1, h2⟩ := tail_bound v
    have hx : (0:ℤ) ≤ (x:ℤ) := Int.natCast_nonneg x
    have hm := mass_nonneg v
    have ht0 : (0:ℤ) ≤ t := by linarith
    simp only [F, score, weight, mass, squares, List.tail_cons]
    constructor
    · linarith
    · nlinarith [mul_nonneg ht0 (sub_nonneg.mpr h1)]

theorem two_terms {t D q m : ℤ} (hm : 0 ≤ m) (hq : 2*m ≤ q) :
    weight [(q-2*m).toNat,m.toNat] = q ∧
      F t D [(q-2*m).toNat,m.toNat] = score t D q m := by
  have h1 : ((q-2*m).toNat : ℤ) = q - 2*m := Int.toNat_of_nonneg (by linarith)
  have h2 : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm
  simp only [F, score, weight, mass, squares, h1, h2]
  constructor <;> ring

end Deficit

#print axioms Deficit.compression
#print axioms Deficit.two_terms
