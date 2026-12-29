import Mathlib.Algebra.CharZero.Infinite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Choose
import Mathlib.RingTheory.RamificationInertia.Basic

open NumberField Ideal UniqueFactorizationMonoid

namespace RowTrade

private theorem remap_factors {K L T : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [CommMonoid T]
    {I : Ideal (𝓞 K)} (hI : I ≠ 0) (f : Ideal (𝓞 K) → Ideal (𝓞 L))
    (d : Ideal (𝓞 L) → T) (e : Ideal (𝓞 K) →* T)
    (he : ∀ P ∈ normalizedFactors I, d (f P) = e P) :
    (((normalizedFactors I).map f).map d).prod = e I := by
  rw [Multiset.map_map, Multiset.map_congr (f := d ∘ f) (g := ⇑e) rfl he,
    ← map_multiset_prod, prod_normalizedFactors_eq hI, normalize_eq]

/-- Distinct norm-preserving prime lifts encode an ordered pair of ideals away from S. -/
theorem lift_pair {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (S : Finset (Ideal (𝓞 K))) (g : Ideal (𝓞 L) → Ideal (𝓞 K))
    (h : ∀ P : Ideal (𝓞 K), Prime P → P ∉ S →
      ∃ Q R : Ideal (𝓞 L), Prime Q ∧ Prime R ∧ Q ≠ R ∧ g Q = P ∧ g R = P ∧
        absNorm Q = absNorm P ∧ absNorm R = absNorm P) :
    let A := {I : Ideal (𝓞 K) // I ≠ 0 ∧ ∀ P ∈ S, ¬ P ∣ I}
    ∃ F : A × A → Ideal (𝓞 L), Function.Injective F ∧
      ∀ z : A × A, absNorm (F z) = absNorm z.1.val * absNorm z.2.val := by
  classical
  intro A
  choose! q r hqr using h
  have spec (x : A) (P : Ideal (𝓞 K)) (hp : P ∈ normalizedFactors x.val) :=
    hqr P (prime_of_normalized_factor P hp)
      (fun hP => x.property.2 P hP (dvd_of_mem_normalizedFactors hp))
  let lifts (z : A × A) :=
    (normalizedFactors z.1.val).map q + (normalizedFactors z.2.val).map r
  have primes (z : A × A) : ∀ Q ∈ lifts z, Prime Q := by
    intro Q hQ
    rcases Multiset.mem_add.mp hQ with hq | hr
    · obtain ⟨P, hp, rfl⟩ := Multiset.mem_map.mp hq
      exact (spec z.1 P hp).1
    · obtain ⟨P, hp, rfl⟩ := Multiset.mem_map.mp hr
      exact (spec z.2 P hp).2.1
  refine ⟨fun z => (lifts z).prod, ?_, ?_⟩
  · let decode (Q : Ideal (𝓞 L)) : Ideal (𝓞 K) × Ideal (𝓞 K) :=
      if q (g Q) = Q then (g Q, 1) else (1, g Q)
    have recover (z : A × A) :
        ((normalizedFactors (lifts z).prod).map decode).prod = (z.1.val, z.2.val) := by
      rw [normalizedFactors_prod_of_prime (primes z)]
      unfold lifts
      rw [Multiset.map_add, Multiset.prod_add,
        remap_factors z.1.property.1 q decode (MonoidHom.inl _ _) (by
          intro P hp
          unfold decode
          rw [(spec z.1 P hp).2.2.2.1, ite_eq_left rfl, MonoidHom.inl_apply]),
        remap_factors z.2.property.1 r decode (MonoidHom.inr _ _) (by
          intro P hp
          have hP := spec z.2 P hp
          unfold decode
          rw [hP.2.2.2.2.1, ite_eq_right hP.2.2.1, MonoidHom.inr_apply]),
        MonoidHom.inl_apply, MonoidHom.inr_apply, Prod.mk_mul_mk, mul_one, one_mul]
    intro x y hxy
    change (lifts x).prod = (lifts y).prod at hxy
    have hval : (x.1.val, x.2.val) = (y.1.val, y.2.val) := by
      rw [← recover x, ← recover y, hxy]
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hval)) (Subtype.ext (congrArg Prod.snd hval))
  · intro z
    change absNorm (lifts z).prod = _
    unfold lifts
    rw [map_multiset_prod, Multiset.map_add, Multiset.prod_add]
    exact congrArg₂ (· * ·)
      (remap_factors z.1.property.1 q absNorm absNorm.toMonoidHom
        (fun P hp => (spec z.1 P hp).2.2.2.2.2.1))
      (remap_factors z.2.property.1 r absNorm absNorm.toMonoidHom
        (fun P hp => (spec z.2 P hp).2.2.2.2.2.2))

end RowTrade

#print axioms RowTrade.lift_pair

namespace RowTrade

open NumberField Ideal

private theorem two_degrees_one {ι : Type} [Fintype ι] (e f : ι → ℕ)
    (he : ∀ i, 0 < e i) (hf : ∀ i, 0 < f i) (hs : ∑ i, e i * f i ≤ 2)
    (a b : ι) (hab : a ≠ b) : f a = 1 ∧ f b = 1 := by
  classical
  have hpair : f a + f b ≤ 2 := calc
    f a + f b ≤ e a * f a + e b * f b :=
      Nat.add_le_add (Nat.le_mul_of_pos_left _ (he a)) (Nat.le_mul_of_pos_left _ (he b))
    _ = ∑ i ∈ ({a, b} : Finset ι), e i * f i := by
      rw [Finset.sum_insert (mt Finset.mem_singleton.mp hab), Finset.sum_singleton]
    _ ≤ ∑ i, e i * f i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ 2 := hs
  have ha := hf a
  have hb := hf b
  omega

theorem split_off_finite {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (hd : Module.finrank K L ≤ 2)
    (z : 𝓞 L) (hz : z ≠ 0)
    (h : ∀ Q : Ideal (𝓞 L), Prime Q → z ∉ Q →
      ∃ R : Ideal (𝓞 L), Prime R ∧ Q ≠ R ∧ R.under (𝓞 K) = Q.under (𝓞 K)) :
    ∃ S : Finset (Ideal (𝓞 K)), (∀ P ∈ S, Prime P) ∧
      ∀ P : Ideal (𝓞 K), Prime P → P ∉ S →
      ∃ Q R : Ideal (𝓞 L), Prime Q ∧ Prime R ∧ Q ≠ R ∧ Q.under (𝓞 K) = P ∧ R.under (𝓞 K) = P ∧
        absNorm Q = absNorm P ∧ absNorm R = absNorm P := by
  classical
  let I : Ideal (𝓞 L) := Ideal.span {z}
  have hI : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hz
  let bad := (UniqueFactorizationMonoid.normalizedFactors I).toFinset
  refine ⟨(bad.image (fun Q : Ideal (𝓞 L) => Q.under (𝓞 K))).filter Prime,
    fun _ hmem => (Finset.mem_filter.mp hmem).2, ?_⟩
  intro P hP hgood
  have hp : P.IsPrime := Ideal.isPrime_of_prime hP
  have hpm : P.IsMaximal := hp.isMaximal hP.ne_zero
  obtain ⟨a⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 L)))
  have ha : Prime a.1 := Ideal.prime_of_mem_primesOver hP.ne_zero a.2
  have hPa : a.1.under (𝓞 K) = P := (a.1.over_def P).symm
  have hza : z ∉ a.1 := by
    intro hmem
    apply hgood
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a.1, ?_, hPa⟩, hP⟩
    exact Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff hI).mpr
      ⟨a.2.1, (Ideal.span_singleton_le_iff_mem a.1).mpr hmem⟩)
  obtain ⟨R, hR, hne, hRa⟩ := h a.1 ha hza
  have hPR := hRa.trans hPa
  let b : P.primesOver (𝓞 L) := ⟨R, Ideal.isPrime_of_prime hR, ⟨hPR.symm⟩⟩
  have hab : a ≠ b := fun heq => hne (congrArg Subtype.val heq)
  have hs := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 L)
  rw [← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L] at hs
  obtain ⟨hfa, hfb⟩ := two_degrees_one
    (fun q : P.primesOver (𝓞 L) => q.1.ramificationIdx (𝓞 K))
    (fun q => q.1.inertiaDeg (𝓞 K))
    (fun q => q.1.ramificationIdx_pos (𝓞 K)) (fun q => q.1.inertiaDeg_pos (𝓞 K))
    (hs.le.trans hd) a b hab
  refine ⟨a.1, b.1, ha, hR, hne, hPa, hPR, ?_, ?_⟩
  · rw [← Ideal.absNorm_pow_inertiaDeg P a.1, hfa, pow_one]
  · have : b.1.IsPrime := b.2.1
    have : b.1.LiesOver P := b.2.2
    rw [← Ideal.absNorm_pow_inertiaDeg P b.1, hfb, pow_one]

end RowTrade

#print axioms RowTrade.split_off_finite
