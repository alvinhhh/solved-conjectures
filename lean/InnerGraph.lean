import InnerDefs

namespace InnerMatrix

section
variable {S : Type} [Monoid S]

private def gen (g h : S) : Inn S :=
  ⟨phi g h, Submonoid.subset_closure ⟨g, h, rfl⟩⟩

private theorem relMul (a b : Inn S) (x y : S) :
    (a * b).val.rel x y ↔ ∃ w, a.val.rel x w ∧ b.val.rel w y :=
  Iff.rfl

private theorem relUnit {T U : S} (hTU : T * U = 1) (x y : S) :
    (gen T U).val.rel x y ↔ y = U * x * T := by
  change (T * U * x = x ∧ x * (T * U) = x ∧ U * x * T = y) ↔ _
  simp [hTU, eq_comm]

private theorem cancelGen {T U : S} (hTU : T * U = 1) (hUT : U * T = 1) :
    gen U T * gen T U = 1 := by
  apply Subtype.ext
  apply Graph.ext
  funext x y
  apply propext
  change (gen U T * gen T U).val.rel x y ↔ x = y
  simp only [relMul, relUnit hUT, relUnit hTU, exists_eq_left]
  rw [← mul_assoc U, ← mul_assoc U, hUT, one_mul, mul_assoc, hUT, mul_one, eq_comm]

private theorem relPower {T U : S} (hTU : T * U = 1) (n : ℕ) (x y : S) :
    (gen T U ^ n).val.rel x y ↔ y = U ^ n * x * T ^ n := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, one_mul, mul_one]
    exact eq_comm
  | succ n ih =>
    rw [pow_succ, relMul]
    simp only [ih, relUnit hTU, exists_eq_left]
    rw [pow_succ' U, pow_succ T]
    simp only [mul_assoc]

private theorem relPartial (P x y : S) :
    (gen P 1).val.rel x y ↔ (P * x = x ∧ x * P = x) ∧ y = x := by
  change (P * 1 * x = x ∧ x * (P * 1) = x ∧ 1 * x * P = y) ↔ _
  rw [mul_one, one_mul]
  constructor
  · rintro ⟨hl, hr, hy⟩
    exact ⟨⟨hl, hr⟩, hy.symm.trans hr⟩
  · rintro ⟨⟨hl, hr⟩, rfl⟩
    exact ⟨hl, hr, hr⟩

private theorem relSandwich {T U : S} (P : S) (hTU : T * U = 1) (n : ℕ) (x y : S) :
    (gen P 1 * gen T U ^ n * gen P 1).val.rel x y ↔
      (P * x = x ∧ x * P = x) ∧
      (P * (U ^ n * x * T ^ n) = U ^ n * x * T ^ n ∧
        (U ^ n * x * T ^ n) * P = U ^ n * x * T ^ n) ∧
      y = U ^ n * x * T ^ n := by
  simp only [relMul, relPartial, relPower hTU]
  constructor
  · rintro ⟨_, ⟨_, ⟨hx, rfl⟩, rfl⟩, hy, hout⟩
    exact ⟨hx, hy, hout⟩
  · rintro ⟨hx, hy, hout⟩
    exact ⟨_, ⟨x, ⟨hx, rfl⟩, rfl⟩, hy, hout⟩

end

-- The target need only be a semigroup. Cancellation happens in the source.
private theorem finitePeriod {M F : Type} [Monoid M] [Semigroup F] [Finite F]
    (f : M →ₙ* F) (c d : M) (hd : d * c = 1) :
    ∃ n : ℕ, 0 < n ∧ f (c ^ n) = f 1 := by
  have step (i j : ℕ) (lt : i < j) (h : f (c ^ i) = f (c ^ j)) :
      ∃ n : ℕ, 0 < n ∧ f (c ^ n) = f 1 := by
    refine ⟨j - i, Nat.sub_pos_of_lt lt, ?_⟩
    have hc := congrArg (fun v => f (d ^ i) * v) h.symm
    change f (d ^ i) * f (c ^ j) = f (d ^ i) * f (c ^ i) at hc
    have cancel : ∀ k : ℕ, d ^ k * c ^ k = 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ' d, pow_succ c, mul_assoc d, ← mul_assoc (d ^ k), ih, one_mul, hd]
    have split : c ^ j = c ^ i * c ^ (j - i) := by
      rw [← pow_add, Nat.add_sub_of_le lt.le]
    rw [← map_mul, ← map_mul, split, ← mul_assoc, cancel i, one_mul] at hc
    exact hc
  by_contra hn
  apply not_injective_infinite_finite (fun i : ℕ => f (c ^ i))
  intro i j h
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (hn (step i j lt h)).elim
  · exact eq
  · exact (hn (step j i gt h.symm)).elim

theorem obstruction {S : Type} [Monoid S] (P T U z q : S)
    (hTU : T * U = 1) (hUT : U * T = 1)
    (hqz : q ≠ z) (hq : P * q = q ∧ q * P = q) (hz : P * z = z ∧ z * P = z)
    (hfix : ∀ n : ℕ, U ^ n * z * T ^ n = z)
    (hsep : ∀ n : ℕ, 0 < n → ∀ x : S, P * x = x → x * P = x →
      P * (U ^ n * x * T ^ n) = U ^ n * x * T ^ n → (U ^ n * x * T ^ n) * P = U ^ n * x * T ^ n → x = z) :
    ¬ IsRF (Inn S)
    := by
  let a (n : ℕ) := gen P 1 * gen T U ^ n * gen P 1
  have pos (n : ℕ) (hn : 0 < n) (x y : S) :
      (a n).val.rel x y ↔ x = z ∧ y = z := by
    unfold a
    rw [relSandwich P hTU]
    constructor
    · rintro ⟨⟨hl, hr⟩, ⟨hl', hr'⟩, hy⟩
      have hx := hsep n hn x hl hr hl' hr'
      exact ⟨hx, by rw [hy, hx, hfix]⟩
    · rintro ⟨rfl, rfl⟩
      rw [hfix]
      exact ⟨hz, hz, rfl⟩
  have distinct : a 0 ≠ a 1 := by
    intro h
    have hq0 : (a 0).val.rel q q := by
      unfold a
      rw [relSandwich P hTU, pow_zero, pow_zero, one_mul, mul_one]
      exact ⟨hq, hq, rfl⟩
    rw [h] at hq0
    exact hqz ((pos 1 Nat.one_pos q q).mp hq0).1
  intro rf
  obtain ⟨F, instS, instF, f, sep⟩ := rf _ _ distinct
  obtain ⟨n, hn, hp⟩ := finitePeriod f (gen T U) (gen U T) (cancelGen hTU hUT)
  have same : a 1 = a n := by
    apply Subtype.ext
    apply Graph.ext
    funext x y
    exact propext ((pos 1 Nat.one_pos x y).trans (pos n hn x y).symm)
  apply sep
  rw [same]
  unfold a
  rw [pow_zero, map_mul, map_mul, map_mul f _ (gen P 1), map_mul, hp]


end InnerMatrix

#print axioms InnerMatrix.obstruction
