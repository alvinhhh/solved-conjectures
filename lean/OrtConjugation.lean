import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Tactic.Ring

/-!
# Complex conjugation on the splitting field

The fixed field of conjugation has index at most two. No root of a
polynomial without real zeros belongs to this fixed field.
-/

open Polynomial NumberField NumberField.ComplexEmbedding

namespace RowTrade

theorem conjugate_model (F : ℤ[X]) (hr : ∀ t : ℝ, eval₂ (Int.castRingHom ℝ) t F ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (σ : L ≃ₐ[ℚ] L),
      Function.Involutive σ ∧ (F.map (Int.castRingHom L)).Splits ∧
      ∀ a : L, eval₂ (Int.castRingHom L) a F = 0 → σ a ≠ a := by
  let p := F.map (Int.castRingHom ℚ)
  let L := p.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : IsGalois ℚ L := ⟨⟩
  obtain ⟨φ⟩ := (inferInstance : Nonempty (L →+* ℂ))
  obtain ⟨τ, hτ⟩ := exists_comp_symm_eq_of_comp_eq (k := ℚ) φ (conjugate φ)
    (Subsingleton.elim _ _)
  have hc : IsConj φ τ.symm := hτ.symm
  refine ⟨L, inferInstance, inferInstance, τ.symm, isConj_apply_apply hc, ?_, ?_⟩
  · have hp : (p.map (algebraMap ℚ L)).Splits := SplittingField.splits p
    unfold p at hp
    rwa [Polynomial.map_map, Subsingleton.elim ((algebraMap ℚ L).comp (Int.castRingHom ℚ))
      (Int.castRingHom L)] at hp
  · intro a ha hfix
    have he : Complex.ofRealHom (φ a).re = φ a :=
      Complex.conj_eq_iff_re.mp ((hc.eq a).symm.trans (congrArg φ hfix))
    apply hr (φ a).re
    apply Complex.ofRealHom.injective
    rw [map_zero, Polynomial.hom_eval₂, he,
      Subsingleton.elim (Complex.ofRealHom.comp (Int.castRingHom ℝ)) (φ.comp (Int.castRingHom L)),
      ← Polynomial.hom_eval₂, ha, map_zero]

theorem involution_base {L : Type} [Field L] [NumberField L] (σ : L ≃ₐ[ℚ] L)
    (hs : Function.Involutive σ) :
    ∃ K : IntermediateField ℚ L, Module.finrank K L ≤ 2 ∧ ∀ a : K, σ (a : L) = (a : L) := by
  refine ⟨IntermediateField.fixedField (Subgroup.zpowers σ), ?_, ?_⟩
  · rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers]
    apply orderOf_le_of_pow_eq_one zero_lt_two
    rw [pow_two]
    exact AlgEquiv.ext hs
  · intro a
    exact (IntermediateField.mem_fixedField_iff _ _).mp a.property σ (Subgroup.mem_zpowers σ)

#print axioms conjugate_model
#print axioms involution_base

end RowTrade

/-!
# A prime ideal fixed by an automorphism obstructs a prime-field root

The leading coefficient clears the denominator of every root. The
excluded nonzero integer of the field contains the differences of
the scaled roots from their conjugates, with multiplicity.
-/

open NumberField Polynomial

namespace RowTrade

variable {L : Type} [Field L] [NumberField L]

private theorem scaled_product (σ : L ≃ₐ[ℚ] L) (c : ℤ) (hc : c ≠ 0)
    (s : Multiset L)
    (hs : ∀ a ∈ s, IsIntegral ℤ ((c : L) * a) ∧ σ a ≠ a) :
    ∃ z : 𝓞 L, z ≠ 0 ∧ ∀ Q : Ideal (𝓞 L), Q.IsPrime →
      (∀ u ∈ Q, RingOfIntegers.mapRingEquiv σ.toRingEquiv u ∈ Q) → z ∉ Q →
      ∀ r : ℤ, ∃ v : 𝓞 L, v ∉ Q ∧
        (v : L) = (c : L) ^ s.card * (s.map ((r : L) - ·)).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨1,one_ne_zero,fun Q hQ _ _ r => ⟨1,hQ.one_notMem,?_⟩⟩
    simp [RingOfIntegers.coe_eq_algebraMap]
  | @cons a s ih =>
    let e := RingOfIntegers.mapRingEquiv σ.toRingEquiv
    obtain ⟨ha,hmove⟩ := hs a (Multiset.mem_cons_self a s)
    let b : 𝓞 L := ⟨(c : L) * a,ha⟩
    have hb : (b : L) = (c : L) * a := rfl
    have hdiff : e b - b ≠ 0 := by
      intro he
      have hh : σ ((c : L) * a) = (c : L) * a :=
        congrArg (fun x : 𝓞 L => (x : L)) (sub_eq_zero.mp he)
      rw [map_mul,map_intCast] at hh
      exact hmove (mul_left_cancel₀ (Int.cast_ne_zero.mpr hc) hh)
    obtain ⟨z,hz,ihz⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    refine ⟨(e b - b) * z, mul_ne_zero hdiff hz, ?_⟩
    intro Q hQ hfix hone r
    have hdn : e b - b ∉ Q := fun h => hone (Q.mul_mem_right _ h)
    obtain ⟨v,hv,he⟩ := ihz Q hQ hfix (fun h => hone (Q.mul_mem_left _ h)) r
    have hu : (c : 𝓞 L) * r - b ∉ Q := by
      intro h
      have h' : e ((c : 𝓞 L) * r - b) ∈ Q := hfix _ h
      rw [map_sub,map_mul,map_intCast,map_intCast] at h'
      have h'' := Q.sub_mem h h'
      rw [sub_sub_sub_cancel_left] at h''
      exact hdn h''
    refine ⟨((c : 𝓞 L) * r - b) * v,hQ.mul_notMem hu hv,?_⟩
    change algebraMap (𝓞 L) L _ = _
    rw [map_mul,map_sub,map_mul,map_intCast,map_intCast,
      ← RingOfIntegers.coe_eq_algebraMap b, hb,
      ← RingOfIntegers.coe_eq_algebraMap v, he,
      Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ]
    ring

/-- All but finitely many invariant primes exclude every integral value
of F. The polynomial need not be monic or square-free. -/
theorem fixed_ideal_obstruction (F : ℤ[X]) (hf : F ≠ 0) (σ : L ≃ₐ[ℚ] L)
    (hsp : (F.map (Int.castRingHom L)).Splits)
    (hm : ∀ a : L, eval₂ (Int.castRingHom L) a F = 0 → σ a ≠ a) :
    ∃ z : 𝓞 L, z ≠ 0 ∧ ∀ Q : Ideal (𝓞 L), Q.IsPrime →
      (∀ u ∈ Q, RingOfIntegers.mapRingEquiv σ.toRingEquiv u ∈ Q) → z ∉ Q →
      ∀ r : ℤ, ((F.eval r : ℤ) : 𝓞 L) ∉ Q := by
  let G := F.map (Int.castRingHom L)
  have hc := leadingCoeff_ne_zero.mpr hf
  have hs : ∀ a ∈ G.roots, IsIntegral ℤ ((F.leadingCoeff : L) * a) ∧ σ a ≠ a := by
    intro a ha
    have hr : eval₂ (Int.castRingHom L) a F = 0 := by
      rw [eval₂_eq_eval_map]
      exact (mem_roots'.mp ha).2
    exact ⟨(Int.castRingHom L).isIntegralElem_leadingCoeff_mul F a hr, hm a hr⟩
  obtain ⟨z,hz,hh⟩ := scaled_product σ F.leadingCoeff hc G.roots hs
  refine ⟨(F.leadingCoeff : 𝓞 L) * z,mul_ne_zero (Int.cast_ne_zero.mpr hc) hz,?_⟩
  intro Q hQ hfix hn r hroot
  have hlead : (F.leadingCoeff : 𝓞 L) ∉ Q := fun h => hn (Q.mul_mem_right _ h)
  obtain ⟨v,hv,he⟩ := hh Q hQ hfix (fun h => hn (Q.mul_mem_left _ h)) r
  have hprod : (F.leadingCoeff : 𝓞 L) * v =
      (F.leadingCoeff : 𝓞 L) ^ G.roots.card * ((F.eval r : ℤ) : 𝓞 L) := by
    have hval : ((F.eval r : ℤ) : L) = (F.leadingCoeff : L) *
        (G.roots.map ((r : L) - ·)).prod := by
      have hv' := hsp.eval_eq_prod_roots ((Int.castRingHom L) r)
      rw [eval_map,eval₂_at_apply,leadingCoeff_map_of_injective (Int.cast_injective (α := L))]
        at hv'
      exact hv'
    apply RingOfIntegers.ext
    simp only [map_mul,map_pow,map_intCast]
    rw [← RingOfIntegers.coe_eq_algebraMap v, he, hval, mul_left_comm]
  exact hQ.mul_notMem hlead hv (hprod.symm ▸ Q.mul_mem_left _ hroot)

end RowTrade

#print axioms RowTrade.fixed_ideal_obstruction
