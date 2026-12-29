import Mathlib.Algebra.Group.Idempotent
import Mathlib.Data.Fintype.Pigeonhole

namespace RegInner

def Fixes {M : Type*} [Monoid M] (s a : M) : Prop :=
  s * a = a ∧ a * s = a

def JTrivial (M : Type*) [Monoid M] : Prop :=
  ∀ a b : M, (∃ x y : M, a = x * b * y) → (∃ u v : M, b = u * a * v) → a = b

def Multiplicative (M : Type*) [Monoid M] : Prop :=
  ∀ s t a : M, Fixes (s * t) a ↔ Fixes s a ∧ Fixes t a

def HasIdempotentPowers (M : Type*) [Monoid M] : Prop :=
  ∀ s : M, ∃ n : ℕ, 0 < n ∧ IsIdempotentElem (s ^ n)

variable {M : Type*} [Monoid M]

theorem JTrivial.multiplicative (hJ : JTrivial M) : Multiplicative M := by
  intro s t a
  constructor
  · rintro ⟨hl, hr⟩
    rw [mul_assoc] at hl
    rw [← mul_assoc] at hr
    have ht : t * a = a :=
      hJ (t * a) a ⟨t, 1, (mul_one _).symm⟩
        ⟨s, 1, by rw [mul_one, hl]⟩
    have hs : a * s = a :=
      hJ (a * s) a ⟨1, s, by rw [one_mul]⟩
        ⟨1, t, by rw [one_mul, hr]⟩
    rw [ht] at hl
    rw [hs] at hr
    exact ⟨⟨hl, hs⟩, ht, hr⟩
  · rintro ⟨⟨hsl, hsr⟩, htl, htr⟩
    exact ⟨by rw [mul_assoc, htl, hsl], by rw [← mul_assoc, hsr, htr]⟩

theorem JTrivial.inner_eq (hJ : JTrivial M) (g h a : M)
    (ha : Fixes (g * h) a) : h * a * g = a := by
  obtain ⟨hg, hh⟩ := (hJ.multiplicative g h a).mp ha
  rw [hh.1, hg.2]

theorem Multiplicative.fixes_pow_iff (hm : Multiplicative M) (s a : M)
    {n : ℕ} (hn : 0 < n) : Fixes (s ^ n) a ↔ Fixes s a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  clear hn
  induction k with
  | zero => rw [pow_one]
  | succ k ih =>
    rw [pow_succ s (k + 1), hm _ _ _, ih, and_self]

theorem Multiplicative.domains_eq_iff (hm : Multiplicative M) {s t : M} {m n : ℕ}
    (hm₀ : 0 < m) (hn₀ : 0 < n) (he : IsIdempotentElem (s ^ m))
    (hf : IsIdempotentElem (t ^ n)) :
    (∀ a, Fixes s a ↔ Fixes t a) ↔ s ^ m = t ^ n := by
  constructor
  · intro h
    have hpow (a : M) : Fixes (s ^ m) a ↔ Fixes (t ^ n) a :=
      (hm.fixes_pow_iff s a hm₀).trans ((h a).trans (hm.fixes_pow_iff t a hn₀).symm)
    have hte := (hpow (s ^ m)).mp ⟨he.eq, he.eq⟩
    have hsf := (hpow (t ^ n)).mpr ⟨hf.eq, hf.eq⟩
    exact hte.2.symm.trans hsf.1
  · intro h a
    rw [← hm.fixes_pow_iff s a hm₀, ← hm.fixes_pow_iff t a hn₀, h]

private theorem sandwich_pow {x y a : M} (ha : x * a * y = a) (n : ℕ) :
    x ^ n * a * y ^ n = a := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul, mul_one]
  | succ n ih =>
    simpa only [pow_succ' x n, pow_succ y n, mul_assoc] using
      (congrArg (fun b => x * b * y) ih).trans ha

theorem Multiplicative.jTrivial (hm : Multiplicative M)
    (hp : HasIdempotentPowers M) : JTrivial M := by
  rintro a b ⟨x, y, h₁⟩ ⟨u, v, h₂⟩
  have ha : x * u * a * (v * y) = a := by
    calc
      _ = x * (u * a * v) * y := by simp only [mul_assoc]
      _ = a := by rw [← h₂, ← h₁]
  obtain ⟨m, hm₀, hleft⟩ := hp (x * u)
  obtain ⟨n, hn₀, hright⟩ := hp (v * y)
  let e := (x * u) ^ (m * n)
  let f := (v * y) ^ (m * n)
  have hk := Nat.mul_pos hm₀ hn₀
  have he : IsIdempotentElem e := by
    unfold e
    rw [pow_mul]
    exact hleft.pow n
  have hf : IsIdempotentElem f := by
    unfold f
    rw [Nat.mul_comm m n, pow_mul]
    exact hright.pow m
  have hef : e * a * f = a := sandwich_pow ha (m * n)
  have hea : e * a = a := by
    calc
      _ = e * (e * a * f) := congrArg (e * ·) hef.symm
      _ = a := by rw [← mul_assoc, ← mul_assoc, he.eq, hef]
  have haf : a * f = a := by
    rw [hea] at hef
    exact hef
  have hxu := (hm.fixes_pow_iff (x * u) e hk).mp ⟨he.eq, he.eq⟩
  have hvy := (hm.fixes_pow_iff (v * y) f hk).mp ⟨hf.eq, hf.eq⟩
  have hue := ((hm x u e).mp hxu).2.1
  have hfv := ((hm v y f).mp hvy).1.2
  symm
  calc
    b = u * (e * a * f) * v := by rw [hef, h₂]
    _ = u * e * a * (f * v) := by simp only [mul_assoc]
    _ = a := by rw [hue, hfv, hea, haf]

theorem multiplicative_iff_jTrivial (hp : HasIdempotentPowers M) :
    Multiplicative M ↔ JTrivial M :=
  ⟨fun hm => hm.jTrivial hp, JTrivial.multiplicative⟩

/-- A repeated power gives a positive period that fixes all sufficiently late powers. -/
theorem hasIdempotentPowers_of_finite (M : Type*) [Monoid M] [Finite M] :
    HasIdempotentPowers M := by
  intro s
  obtain ⟨i, j, hij, heq⟩ : ∃ i j : ℕ, i < j ∧ s ^ i = s ^ j := by
    obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => s ^ k)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j, h, heq⟩
    · exact ⟨j, i, h, heq.symm⟩
  let d := j - i
  have hd : 0 < d := Nat.sub_pos_of_lt hij
  have hi : s ^ d * s ^ i = s ^ i := by
    unfold d
    rw [← pow_add, Nat.sub_add_cancel hij.le, ← heq]
  let k := d * (i + 1)
  have hik : i ≤ k := (Nat.le_succ i).trans (Nat.le_mul_of_pos_left _ hd)
  have hk : s ^ d * s ^ k = s ^ k := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hik
    rw [hr, pow_add, ← mul_assoc, hi]
  have hpow (r : ℕ) : (s ^ d) ^ r * s ^ k = s ^ k := by
    induction r with
    | zero => rw [pow_zero, one_mul]
    | succ r ih => rw [pow_succ, mul_assoc, hk, ih]
  refine ⟨k, Nat.mul_pos hd (Nat.succ_pos i), ?_⟩
  have h := hpow (i + 1)
  rw [← pow_mul] at h
  exact h

theorem multiplicative_iff_jTrivial_of_finite [Finite M] :
    Multiplicative M ↔ JTrivial M :=
  multiplicative_iff_jTrivial (hasIdempotentPowers_of_finite M)

end RegInner
