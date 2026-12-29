import OrtBound
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots

/-!
# Uniform control of slopes and the prime implication

The bound on the number of exceptional slopes is unconditional.
The change of quantifiers to exclude every slope on the same prime
uses the stated prime-avoidance hypothesis. The final module proves
it using ideal counts.
-/

open Finset Polynomial

namespace RowTrade

private theorem nonzero_reduction (F : ℤ[X]) (hf : F ≠ 0)
    (p : ℕ) (hp : F.leadingCoeff.natAbs < p) :
    F.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  have hx : (↑F.leadingCoeff : ZMod p) = 0 := by
    have hg := congrArg (fun g : (ZMod p)[X] => g.coeff F.natDegree) h
    rw [coeff_map, coeff_zero] at hg
    exact hg
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx
  have hle := Int.natAbs_le_of_dvd_ne_zero hdvd (leadingCoeff_ne_zero.mpr hf)
  exact (Nat.not_le.mpr hp) (by simpa using hle)

/-- For every fixed support bound, only boundedly many slopes can work
over any sufficiently large prime field. -/
theorem few_slopes (B : ℕ) :
    ∃ C N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N < p → ∀ S : Finset (ZMod p),
      (∀ k ∈ S, Small B k) → S.card ≤ C := by
  obtain ⟨F,hn,hh⟩ := polynomial_certificate B
  have hf : F ≠ 0 := fun h => hn 0 (by rw [h, eval₂_zero])
  refine ⟨F.natDegree, F.leadingCoeff.natAbs, ?_⟩
  intro p _ hp S hs
  let G := F.map (Int.castRingHom (ZMod p))
  have hg : G ≠ 0 := nonzero_reduction F hf p hp
  have hsub : S ⊆ G.roots.toFinset := by
    intro k hk
    rw [Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
    unfold G
    rw [eval_map]
    exact hh (ZMod p) k (hs k hk)
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    (card_roots_map_le_natDegree F))

/-- The number-theoretic input to the unboundedness implication. -/
def PrimeAvoidance : Prop :=
  ∀ F : ℤ[X], (∀ t : ℝ, eval₂ (Int.castRingHom ℝ) t F ≠ 0) →
    ∀ N : ℕ, ∃ p > N, Nat.Prime p ∧ ∀ k : ZMod p, eval₂ (Int.castRingHom (ZMod p)) k F ≠ 0

theorem unbounded_of_prime_avoidance (h : PrimeAvoidance) (B N : ℕ) :
    ∃ p > max 2 N, ∃ hp : Nat.Prime p,
      letI : Fact p.Prime := ⟨hp⟩
      ∀ k : ZMod p, ¬Small B k := by
  obtain ⟨F,hr,hF⟩ := polynomial_certificate B
  obtain ⟨p,hl,hp,hz⟩ := h F hr (max 2 N)
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨p,hl,hp,fun k hk => hz k (hF (ZMod p) k hk)⟩

end RowTrade

#print axioms RowTrade.few_slopes
#print axioms RowTrade.unbounded_of_prime_avoidance
