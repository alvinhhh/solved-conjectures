import OrtOrbit
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.NormNum

/-!
# One integer polynomial for every row bound

The same polynomial controls all finite fields. It has no real root,
including at the two slopes omitted in the problem.
-/

open Finset Polynomial

namespace RowTrade

def Small {K : Type*} [Field K] [Fintype K] [DecidableEq K] (B : ℕ) (k : K) : Prop :=
  k ≠ 0 ∧ k ≠ 1 ∧ ∃ π : Equiv.Perm K, π ≠ 1 ∧ Orthogonal π k ∧ (moved π).card ≤ B

open Classical in
noncomputable def obstruction (B : ℕ) : ℤ[X] :=
  ∏ m ∈ range (B+1), ∏ P : Equiv.Perm (Fin m), ∏ Q : Equiv.Perm (Fin m),
    ∏ b : Fin m, if Connected P Q then pattern P Q b else 1

theorem obstruction_real (B : ℕ) (t : ℝ) (ht : t ≠ 0) (ho : t ≠ 1) :
    eval₂ (Int.castRingHom ℝ) t (obstruction B) ≠ 0 := by
  classical
  change eval₂RingHom (Int.castRingHom ℝ) t (obstruction B) ≠ 0
  simp only [obstruction, map_prod, Finset.prod_ne_zero_iff]
  intro m _ P _ Q _ b _
  split_ifs with hc
  · exact real_roots P Q hc b t ht ho
  · simp

theorem obstruction_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (B : ℕ) (k : K) (h : Small B k) :
    eval₂ (Int.castRingHom K) k (obstruction B) = 0 := by
  classical
  obtain ⟨_,hk,π,hne,ho,hB⟩ := h
  obtain ⟨m,hm,P,Q,hc,b,hz⟩ := bounded_pattern π k hk ho hne
  change eval₂RingHom (Int.castRingHom K) k (obstruction B) = 0
  simp only [obstruction, map_prod]
  refine Finset.prod_eq_zero (mem_range.mpr (Nat.lt_succ_of_le (hm.trans hB))) ?_
  refine Finset.prod_eq_zero (mem_univ P) ?_
  refine Finset.prod_eq_zero (mem_univ Q) ?_
  refine Finset.prod_eq_zero (mem_univ b) ?_
  rw [ite_eq_left hc]
  exact hz

def Controls (B : ℕ) (F : ℤ[X]) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (k : K), Small B k →
    eval₂ (Int.castRingHom K) k F = 0

private theorem strip (B : ℕ) (F : ℤ[X])
    (hr : ∀ t : ℝ, t ≠ 0 → t ≠ 1 → eval₂ (Int.castRingHom ℝ) t F ≠ 0)
    (hF : Controls B F) :
    ∃ G : ℤ[X], (∀ t : ℝ, eval₂ (Int.castRingHom ℝ) t G ≠ 0) ∧ Controls B G := by
  classical
  generalize hn : F.natDegree = n
  induction n using Nat.strong_induction_on generalizing F with
  | h n ih =>
    by_cases hx : ∀ t : ℝ, eval₂ (Int.castRingHom ℝ) t F ≠ 0
    · exact ⟨F, hx, hF⟩
    obtain ⟨t,ht⟩ := not_forall.mp hx
    replace ht := not_not.mp ht
    have ht' : t = 0 ∨ t = 1 :=
      or_iff_not_imp_left.mpr (fun h0 => Classical.byContradiction fun h1 => hr t h0 h1 ht)
    obtain ⟨a,ha,he⟩ : ∃ a : ℤ, (a = 0 ∨ a = 1) ∧ (Int.castRingHom ℝ) a = t := by
      rcases ht' with rfl | rfl
      · exact ⟨0, Or.inl rfl, map_zero _⟩
      · exact ⟨1, Or.inr rfl, map_one _⟩
    rw [← he, eval₂_at_apply] at ht
    have hy : F.IsRoot a := by
      change (↑(F.eval a) : ℝ) = 0 at ht
      exact Int.cast_eq_zero.mp ht
    obtain ⟨G,hg⟩ := dvd_iff_isRoot.mpr hy
    have hnz : F ≠ 0 := by
      intro hz
      apply hr 2 (by norm_num) (by norm_num)
      rw [hz, eval₂_zero]
    have hgn : G ≠ 0 := fun h => hnz (by rw [hg,h,mul_zero])
    have hlt : G.natDegree < n := by
      rw [← hn, hg, natDegree_mul (X_sub_C_ne_zero a) hgn, natDegree_X_sub_C]
      omega
    refine ih _ hlt G ?_ ?_ rfl
    · intro y h0 h1 hz
      apply hr y h0 h1
      rw [hg, eval₂_mul, hz, mul_zero]
    · intro K _ _ _ k hs
      have h := hF K k hs
      rw [hg, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C] at h
      refine (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ?_)
      rcases ha with rfl | rfl
      · rw [map_zero]
        exact hs.1
      · rw [map_one]
        exact hs.2.1

theorem polynomial_certificate (B : ℕ) :
    ∃ F : ℤ[X], (∀ t : ℝ, eval₂ (Int.castRingHom ℝ) t F ≠ 0) ∧ Controls B F :=
  strip B (obstruction B) (obstruction_real B) (fun _ _ _ _ k => obstruction_zero B k)

end RowTrade

#print axioms RowTrade.obstruction_real
#print axioms RowTrade.obstruction_zero
#print axioms RowTrade.polynomial_certificate
