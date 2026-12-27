import PsiAlgebra

/-! The two fourth-power tests and the zero test, with the actual clearing
factors from the dissection. The polynomial comparisons are hypotheses. -/

namespace PsiTower

section Sections

variable {C : Type*} [Zero C]

/-- On nonnegative exponents, the coefficient of t^m after applying U_D. -/
def sectionCoeff (D : ℕ) (a : ℕ → C) (m : ℕ) : C :=
  if m % 3 = D then a (3 * m) else 0

theorem three_sections (D : ℕ) (a : ℕ → C) (m : ℕ) :
    sectionCoeff D (sectionCoeff 0 (sectionCoeff 0 a)) m =
      if m % 3 = D then a (27 * m) else 0 := by
  have hz (b : ℕ → C) (j : ℕ) : sectionCoeff 0 b (3 * j) = b (3 * (3 * j)) := by
    unfold sectionCoeff
    split
    · rfl
    · omega
  change (if m % 3 = D then sectionCoeff 0 (sectionCoeff 0 a) (3 * m) else 0) = _
  rw [hz, hz, show 3 * (3 * (3 * m)) = 27 * m by omega]

theorem progression16 (G a : ℕ → C) (hin : ∀ n, a (45 + 24 * n) = G n)
    (hzero : sectionCoeff 2 (sectionCoeff 0 (sectionCoeff 0 a)) = fun _ => 0)
    (j : ℕ) : G (27 * j + 24) = 0 := by
  have h := congrFun hzero (24 * j + 23)
  rw [three_sections] at h
  split at h
  · rw [show 27 * (24 * j + 23) = 45 + 24 * (27 * j + 24) by omega, hin] at h
    exact h
  · omega

theorem progression32 (G a T : ℕ → C) (hin : ∀ n, a (93 + 24 * n) = G n)
    (heq : sectionCoeff 0 (sectionCoeff 0 (sectionCoeff 0 a)) = T)
    (j : ℕ) : G (27 * j + 13) = T (15 + 24 * j) := by
  have h := congrFun heq (15 + 24 * j)
  rw [three_sections] at h
  split at h
  · rw [show 27 * (15 + 24 * j) = 93 + 24 * (27 * j + 13) by omega, hin] at h
    exact h
  · omega

theorem triangular_exclusion (i j n : ℕ) : i * (i + 1) + 3 * j ≠ 3 * n + 1 := by
  have h := Nat.mul_mod i (i + 1) 3
  have hi : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hi with h₀ | h₁ | h₂
  · rw [h₀, Nat.zero_mul] at h
    omega
  · rw [h₁, Nat.one_mul] at h
    omega
  · rw [show (i + 1) % 3 = 0 by omega, Nat.mul_zero] at h
    omega

theorem progression81 (G a T : ℕ → C) (hin : ∀ n, a (93 + 24 * n) = G n)
    (heq : sectionCoeff 0 (sectionCoeff 0 (sectionCoeff 0 a)) = T)
    (hsupp : ∀ n, T (15 + 24 * n) ≠ 0 → ∃ i j : ℕ, n = i * (i + 1) + 3 * j)
    (r : ℕ) : G (81 * r + 40) = 0 := by
  rw [show 81 * r + 40 = 27 * (3 * r + 1) + 13 by omega, progression32 G a T hin heq]
  by_contra hn
  obtain ⟨i, j, hij⟩ := hsupp _ hn
  exact triangular_exclusion i j r hij.symm

end Sections

variable {K : Type*} [Field K]

/-- The reciprocal of E^m in the k = 4 calculation. -/
def scale4 (a b c d e f : K) : K :=
  a ^ 5 * b ^ 6 * c ^ 8 * d ^ 8 * e ^ 11 * f ^ 2

/-- The reciprocal of E^m in the k = 5 calculation. -/
def scale5 (a b c d e f g : K) : K :=
  a ^ 5 * b ^ 6 * c ^ 8 * d ^ 8 * e ^ 8 * f ^ 11 * g ^ 2

def H5 (b c d e f g : K) : K := Z b ^ 2 * Z c * Z d * Z e * Z f * Z g

def direct5 (a b c d e f g u₁ u₅ : K) : K :=
  Z a * Z b ^ 5 * Z c ^ 5 * Z d ^ 4 * Z e ^ 4 * Z f ^ 5 * Z g *
  (u₁ - u₁ ^ 3) * (u₅ - u₅ ^ 3)

theorem scale4_ne {a b c d e f : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) :
    scale4 a b c d e f ≠ 0 := by
  have hab := mul_ne_zero (pow_ne_zero 5 ha) (pow_ne_zero 6 hb)
  have habcd := mul_ne_zero (mul_ne_zero hab (pow_ne_zero 8 hc)) (pow_ne_zero 8 hd)
  exact mul_ne_zero (mul_ne_zero habcd (pow_ne_zero 11 he)) (pow_ne_zero 2 hf)

theorem scale5_ne {a b c d e f g : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (he : e ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0) :
    scale5 a b c d e f g ≠ 0 := by
  have hab := mul_ne_zero (pow_ne_zero 5 ha) (pow_ne_zero 6 hb)
  have habcd := mul_ne_zero (mul_ne_zero hab (pow_ne_zero 8 hc)) (pow_ne_zero 8 hd)
  have habcde := mul_ne_zero habcd (pow_ne_zero 8 he)
  exact mul_ne_zero (mul_ne_zero habcde (pow_ne_zero 11 hf)) (pow_ne_zero 2 hg)

theorem zero_test {a b c d e f F : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (hzero : scale4 a b c d e f * F = 0) : F = 0 :=
  (mul_eq_zero.mp hzero).resolve_left (scale4_ne ha hb hc hd he hf)

theorem reference5 (a b f g : K) :
    X a b ^ 5 * X f g ^ 3 = b ^ 10 * g ^ 6 / (a ^ 5 * f ^ 3) := by
  unfold X
  rw [div_pow, div_pow, div_mul_div_comm]
  ring

theorem scale5_reference {a b c d e f g : K} (ha : a ≠ 0) (hf : f ≠ 0) :
    scale5 a b c d e f g * (X a b ^ 5 * X f g ^ 3) = H5 b c d e f g := by
  calc
    _ = (X a b * a) ^ 5 * b ^ 6 * c ^ 8 * d ^ 8 * e ^ 8 * f ^ 8 *
        (X f g * f) ^ 3 * g ^ 2 := by unfold scale5; ring
    _ = _ := by rw [X_mul ha, X_mul hf]; unfold H5 Z; ring

theorem scale5_target {a b c d e f g : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    scale5 a b c d e f g * (X b c * X a b ^ 3) =
      a ^ 2 * b ^ 11 * c ^ 10 * d ^ 8 * e ^ 8 * f ^ 11 * g ^ 2 := by
  calc
    _ = a ^ 2 * (X a b * a) ^ 3 * b ^ 5 * (X b c * b) * c ^ 8 *
        d ^ 8 * e ^ 8 * f ^ 11 * g ^ 2 := by unfold scale5; ring
    _ = _ := by rw [X_mul ha, X_mul hb]; ring

section Leading

variable {R k : Type*} [CommRing R] [Field k] [CharP k 3]

omit [CharP k 3] in
/-- In applications ι embeds the power series into the Laurent series,
and c takes the constant coefficient. -/
theorem residue_ne (ι : R →+* K) (hi : Function.Injective ι) (c : R →+* k)
    {a : R} (ha : c a ≠ 0) : ι a ≠ 0 := by
  intro hz
  have ha₀ : a = 0 := hi (hz.trans (map_zero ι).symm)
  exact ha (by rw [ha₀, map_zero])

theorem one_plus_one_ne : (1 : k) + 1 ≠ 0 := by
  intro h
  have ht : (1 : k) + 1 + 1 = 0 := by
    calc
      _ = (3 : k) := by ring
      _ = 0 := three_zero
  rw [h, zero_add] at ht
  exact one_ne_zero ht

/-- The factors that select the middle branch when v and w have the same
positive leading power and leading coefficient one. -/
theorem outer_factors (ι : R →+* K) (hi : Function.Injective ι) (c : R →+* k)
    {s a b : R} {v w : K} (hs : ι s ≠ 0) (hs₀ : c s = 0)
    (ha : c a = 1) (hb : c b = 1) (hv : v = ι s * ι a) (hw : w = ι s * ι b) :
    v + w ^ 2 - 1 ≠ 0 ∧ v + w ^ 2 + w ≠ 0 := by
  have hl : ι (s * a + (s * b) ^ 2 - 1) ≠ 0 := by
    apply residue_ne ι hi c
    simp [hs₀]
  have hr : ι (a + s * b ^ 2 + b) ≠ 0 := by
    apply residue_ne ι hi c
    rw [map_add, map_add, map_mul, hs₀, zero_mul, add_zero, ha, hb]
    exact one_plus_one_ne
  rw [map_sub, map_add, map_pow, map_mul, map_mul, map_one] at hl
  rw [hv, hw]
  refine ⟨hl, ?_⟩
  have heq : ι s * ι a + (ι s * ι b) ^ 2 + ι s * ι b = ι s * ι (a + s * b ^ 2 + b) := by
    rw [map_add, map_add, map_mul, map_pow]
    ring
  rw [heq]
  exact mul_ne_zero hs hr

/-- A common nonzero leading power and coefficient one exclude the other
fourth roots, without any completeness assumption. -/
theorem leading_factors (ι : R →+* K) (hi : Function.Injective ι) (c : R →+* k)
    {a b : R} {s F T : K} (hs : s ≠ 0) (ha : c a = 1) (hb : c b = 1)
    (hF : F = s * ι a) (hT : T = s * ι b) :
    (F + T) * (F ^ 2 + T ^ 2) ≠ 0 := by
  have hp : ι (a + b) ≠ 0 := by
    apply residue_ne ι hi c
    rw [map_add, ha, hb]
    exact one_plus_one_ne
  have hq : ι (a ^ 2 + b ^ 2) ≠ 0 := by
    apply residue_ne ι hi c
    rw [map_add, map_pow, map_pow, ha, hb, one_pow]
    exact one_plus_one_ne
  rw [map_add] at hp
  rw [map_add, map_pow, map_pow] at hq
  rw [hF, hT, ← mul_add, mul_pow, mul_pow, ← mul_add]
  exact mul_ne_zero (mul_ne_zero hs hp) (mul_ne_zero (pow_ne_zero 2 hs) hq)

end Leading

variable [CharP K 3]

theorem direct5_scale {a b c d e f g u₁ u₅ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (h₁ : Dissection b c) (h₅ : Dissection f g)
    (hu₁ : u₁ ^ 3 = X b c ^ 4) (hu₅ : u₅ ^ 3 = X f g ^ 4) :
    (scale5 a b c d e f g * (X b c * X a b ^ 3)) ^ 4 =
      direct5 a b c d e f g u₁ u₅ := by
  have h₁' : u₁ - u₁ ^ 3 = b ^ 4 := by rw [fourth_of_root hb hc h₁ hu₁]; ring
  have h₅' : u₅ - u₅ ^ 3 = f ^ 4 := by rw [fourth_of_root hf hg h₅ hu₅]; ring
  rw [scale5_target ha hb]
  unfold direct5 Z
  rw [h₁', h₅']
  ring

/-- The direct certificate needs no choice of a quadratic branch. -/
theorem direct_test {a b c d e f g F : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (he : e ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (h₁ : Dissection b c) (h₅ : Dissection f g)
    (hcert : (scale5 a b c d e f g * F) ^ 4 = direct5 a b c d e f g (U b c) (U f g))
    (hlead : (F + X b c * X a b ^ 3) * (F ^ 2 + (X b c * X a b ^ 3) ^ 2) ≠ 0) :
    F = X b c * X a b ^ 3 := by
  apply fourth_injective_at _ hlead
  apply mul_left_cancel₀ (pow_ne_zero 4 (scale5_ne ha hb hc hd he hf hg))
  rw [← mul_pow, ← mul_pow, hcert]
  exact (direct5_scale ha hb hc hf hg h₁ h₅ (cube_U hb hc h₁) (cube_U hf hg h₅)).symm

/-- The denominator certificate with the clearing factor, reference and roots
all specified in terms of the seven inputs E₀ through E₆. -/
theorem denominator_test {a b c d e f g F : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (he : e ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (h₀ : Dissection a b) (h₁ : Dissection b c) (h₅ : Dissection f g)
    (hl : U a b ^ 2 + U b c ^ 2 - 1 ≠ 0) (hr : U a b ^ 2 + U b c ^ 2 + U b c ≠ 0)
    (hcert : U f g ^ 9 * (1 - U b c ^ 3) * (scale5 a b c d e f g * F) ^ 4 =
      H5 b c d e f g ^ 4)
    (hlead : (F + X b c * X a b ^ 3) * (F ^ 2 + (X b c * X a b ^ 3) ^ 2) ≠ 0) :
    F = X b c * X a b ^ 3 := by
  have hq := (tower ha hb hc h₀ h₁ hl hr).1
  have hv : X a b ^ 5 * X f g ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 5 (X_ne_zero ha hb)) (pow_ne_zero 3 (X_ne_zero hf hg))
  have hh : H5 b c d e f g ≠ 0 := by
    rw [← scale5_reference ha hf]
    exact mul_ne_zero (scale5_ne ha hb hc hd he hf hg) hv
  refine denominator_target (cube_U ha hb h₀) (cube_U hb hc h₁) (cube_U hf hg h₅)
    hq hh hv ?_ hcert hlead
  apply (eq_div_iff hv).2
  rw [← scale5_reference ha hf]
  ring

end PsiTower
