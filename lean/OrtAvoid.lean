import OrtPrime
import OrtAsymptotic
import OrtSplitting
import OrtConjugation
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Simultaneous prime avoidance by quadratic splitting

Conjugation on the splitting field moves every root. If almost every prime
ideal were moved as well, almost every prime of the fixed field would
have two norm-preserving lifts. The ideal counts exclude this.
-/

open Polynomial NumberField

namespace RowTrade

private theorem invariant_prime {L : Type} [Field L] [NumberField L]
    (σ : L ≃ₐ[ℚ] L) (hs : Function.Involutive σ) (z : 𝓞 L) (hz : z ≠ 0) :
    ∃ Q : Ideal (𝓞 L), Prime Q ∧ z ∉ Q ∧
      ∀ u ∈ Q, RingOfIntegers.mapRingEquiv σ.toRingEquiv u ∈ Q := by
  obtain ⟨K,hdeg,hfix⟩ := involution_base σ hs
  let e := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  by_contra hn
  have hmove (Q : Ideal (𝓞 L)) (hq : Prime Q) (hne : z ∉ Q) :
      ∃ R : Ideal (𝓞 L), Prime R ∧ Q ≠ R ∧ R.under (𝓞 K) = Q.under (𝓞 K) := by
    have hr : Prime (Q.comap e.toRingHom) := by
      apply Ideal.prime_of_isPrime
      · intro he
        exact hq.ne_zero (Ideal.eq_bot_of_comap_eq_bot' (f := e.toRingHom) e.surjective he)
      · exact (Ideal.isPrime_of_prime hq).comap _
    refine ⟨Q.comap e.toRingHom,hr,?_,?_⟩
    · intro he
      apply hn
      refine ⟨Q,hq,hne,fun u hu => ?_⟩
      rw [he] at hu
      exact hu
    · ext x
      rw [Ideal.mem_under,Ideal.mem_comap,Ideal.mem_under]
      have hx : e.toRingHom (algebraMap (𝓞 K) (𝓞 L) x) = algebraMap (𝓞 K) (𝓞 L) x := by
        apply RingOfIntegers.ext
        exact hfix (x : K)
      rw [hx]
  obtain ⟨S,hS,hlift⟩ := split_off_finite hdeg z hz hmove
  obtain ⟨F,hi,he⟩ := lift_pair S (fun Q : Ideal (𝓞 L) => Q.under (𝓞 K)) hlift
  exact no_ideal_pair S hS F hi he

theorem prime_avoidance : PrimeAvoidance := by
  intro F hr N
  have hf : F ≠ 0 := fun h => hr 0 (by rw [h, eval₂_zero])
  obtain ⟨L,_,_,σ,hs,hsp,hm⟩ := conjugate_model F hr
  obtain ⟨z,hz,hex⟩ := fixed_ideal_obstruction F hf σ hsp hm
  obtain ⟨Q,hQ,hout,hfix⟩ := invariant_prime σ hs (z * N.factorial)
    (mul_ne_zero hz (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)))
  let : Q.IsPrime := Ideal.isPrime_of_prime hQ
  have : Finite (𝓞 L ⧸ Q) := (Ideal.absNorm_ne_zero_iff Q).mp
    (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr hQ.ne_zero))
  let p := ringChar (𝓞 L ⧸ Q)
  have hp : Nat.Prime p := CharP.prime_ringChar _
  have hpin : (p : 𝓞 L) ∈ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero _ p
  have hbig : N < p := by
    by_contra! hle
    obtain ⟨m,he⟩ := Nat.dvd_factorial hp.pos hle
    apply hout
    rw [he,Nat.cast_mul]
    exact Q.mul_mem_left _ (Q.mul_mem_right _ hpin)
  refine ⟨p,hbig,hp,?_⟩
  intro k hk
  obtain ⟨r,rfl⟩ := ZMod.intCast_surjective k
  change F.eval₂ (Int.castRingHom (ZMod p)) (Int.castRingHom (ZMod p) r) = 0 at hk
  rw [eval₂_at_apply] at hk
  obtain ⟨m,he⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hk
  apply hex Q (Ideal.isPrime_of_prime hQ) hfix (fun h => hout (Q.mul_mem_right _ h)) r
  rw [he,Int.cast_mul,Int.cast_natCast]
  exact Q.mul_mem_right _ hpin

/-- No absolute support bound works, even with a free choice of slope
at each prime and with an arbitrary finite initial segment omitted. -/
theorem unbounded_rows (B N : ℕ) :
    ∃ p > max 2 N, ∃ hp : Nat.Prime p,
      letI : Fact p.Prime := ⟨hp⟩
      ∀ k : ZMod p, ¬Small B k :=
  unbounded_of_prime_avoidance prime_avoidance B N

private theorem normalized {K : Type} [Field K] {a b : K} (ha : a ≠ 0)
    (π : Equiv.Perm K)
    (h : Function.Injective (fun z : K × K => (a * π z.1 + z.2, b * z.1 + z.2))) :
    Orthogonal π (b / a) := by
  apply (orthogonal_iff π (b / a)).mpr
  intro x y hxy
  have he := congrArg (fun t => a * t) hxy
  change a * (b / a * x - π x) = a * (b / a * y - π y) at he
  rw [mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ ha] at he
  have hh : (x,-(a * π x)) = (y,-(a * π y)) := by
    apply h
    exact Prod.ext (by simp) (by simpa only [sub_eq_add_neg] using he)
  exact congrArg Prod.fst hh

/-- For arbitrarily large odd primes, every admissible pair of slopes
and every nontrivial orthogonality-preserving row permutation move
more rows than the prescribed bound. -/
theorem no_uniform_row_bound (B N : ℕ) :
    ∃ p > max 2 N, ∃ hp : Nat.Prime p,
      letI : Fact p.Prime := ⟨hp⟩
      ∀ a b : ZMod p, a ≠ 0 → b ≠ 0 → b ≠ a →
      ∀ π : Equiv.Perm (ZMod p), π ≠ 1 →
        Function.Injective (fun z : ZMod p × ZMod p => (a * π z.1 + z.2, b * z.1 + z.2)) →
        B < (Finset.univ.filter fun i => π i ≠ i).card := by
  obtain ⟨p,hp',hp,h⟩ := unbounded_rows B N
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨p,hp',hp,?_⟩
  intro a b ha hb hba π hπ ort
  exact lt_of_not_ge (fun hB => h (b / a) ⟨div_ne_zero hb ha,
    fun hx => hba ((div_eq_one_iff_eq ha).mp hx),π,hπ,normalized ha π ort,hB⟩)

end RowTrade

#print axioms RowTrade.prime_avoidance
#print axioms RowTrade.unbounded_rows
#print axioms RowTrade.no_uniform_row_bound
