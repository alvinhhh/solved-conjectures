import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring

namespace RankKernel

open MvPolynomial

variable {F : Type} [Field F] {k : ℕ}

private theorem shift_degree (p : MvPolynomial (Fin k) F) (hp : p.totalDegree ≤ 1)
    (a : F) (n : ℕ) :
    (p ^ (n + 1) - (p - C a) ^ (n + 1)).totalDegree ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show p ^ (n + 1 + 1) - (p - C a) ^ (n + 1 + 1) =
        (p ^ (n + 1) - (p - C a) ^ (n + 1)) * p + (p - C a) ^ (n + 1) * C a by
          rw [pow_succ _ (n + 1), pow_succ _ (n + 1)]
          ring]
    refine (totalDegree_add ..).trans (max_le ?_ ?_)
    · exact (totalDegree_mul ..).trans (Nat.add_le_add ih hp)
    · refine (totalDegree_mul ..).trans ?_
      rw [totalDegree_C, Nat.add_zero]
      exact (totalDegree_pow ..).trans <| (Nat.mul_le_mul_left _
        ((totalDegree_sub_C_le p a).trans hp)).trans_eq (Nat.mul_one _)

private theorem linear_rep (L : (Fin k → F) →ₗ[F] F) :
    ∃ p : MvPolynomial (Fin k) F, p.totalDegree ≤ 1 ∧ ∀ x, eval x p = L x := by
  refine ⟨∑ i : Fin k, X i * C (L (Pi.single i 1)), ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul ..).trans (by simp)
  · intro x
    have hx : (∑ i, x i • (Pi.single i 1 : Fin k → F)) = x := by
      simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
    simpa only [map_sum, map_mul, eval_X, eval_C, L.map_smul, smul_eq_mul]
      using congrArg L hx

variable [Fintype F]

private theorem perm_rep (hq : 2 < Fintype.card F) (f : Equiv.Perm F)
    (L : (Fin k → F) →ₗ[F] F) :
    ∃ p : MvPolynomial (Fin k) F, p.totalDegree ≤ Fintype.card F - 2 ∧
      ∀ x, eval x p = f (L x) := by
  obtain ⟨p, hp, he⟩ := linear_rep L
  let n := Fintype.card F - 1
  refine ⟨∑ a : F, C (f a) * ((p ^ n - (p - C a) ^ n) + 1), ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro a _
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C, Nat.zero_add]
    refine (totalDegree_add ..).trans (max_le ?_ (by simp))
    rw [show n = Fintype.card F - 2 + 1 by unfold n; omega]
    exact shift_degree p hp a _
  · intro x
    have hz : (∑ a, f a) = 0 := by
      exact (Equiv.sum_comp f (fun a => a)).trans (by
        simpa using FiniteField.sum_pow_lt_card_sub_one F 1 (by omega))
    simp only [map_sum, map_mul, map_add, map_sub, map_pow, eval_C, map_one, he]
    simp_rw [show ∀ a, f a * (L x ^ n - (L x - a) ^ n + 1) =
        f a * L x ^ n + f a * (1 - (L x - a) ^ n) by intro a; ring]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hz, zero_mul, zero_add,
      Fintype.sum_eq_single (L x)]
    · simp [zero_pow (show n ≠ 0 by unfold n; omega)]
    · intro a ha
      rw [FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr (Ne.symm ha)),
        sub_self, mul_zero]

/-- A sum of permuted linear forms constant on more than a fraction
`(q - 2) / q` of the space is constant everywhere. -/
theorem switch_extend {F J : Type} [Field F] [Fintype F] [Fintype J] {k : ℕ}
    (hq : 2 < Fintype.card F) (L : J → (Fin k → F) →ₗ[F] F)
    (f : J → Equiv.Perm F) (s : Finset J) (c : F) (S : Finset (Fin k → F))
    (hc : Fintype.card F * S.card > (Fintype.card F - 2) * Fintype.card (Fin k → F))
    (hv : ∀ x ∈ S, (∑ i ∈ s, f i (L i x)) = c) :
    ∀ x, (∑ i ∈ s, f i (L i x)) = c := by
  classical
  choose p hd he using fun i => perm_rep hq (f i) (L i)
  let P := (∑ i ∈ s, p i) - C c
  have hP : P.totalDegree ≤ Fintype.card F - 2 :=
    (totalDegree_sub_C_le _ _).trans (totalDegree_finsetSum_le fun i _ => hd i)
  have hval (x : Fin k → F) : eval x P = (∑ i ∈ s, f i (L i x)) - c := by
    simp only [P, map_sub, map_sum, eval_C, he]
  have hzero : P = 0 := by
    by_contra hn
    have hz := schwartz_zippel_totalDegree hn Finset.univ
    rw [Fintype.piFinset_univ, Finset.card_univ, div_le_div_iff₀ (by positivity)
      (by positivity)] at hz
    let Z := Finset.univ.filter fun x => eval x P = 0
    have hb : Z.card * Fintype.card F ≤ P.totalDegree * Fintype.card F ^ k := by
      exact_mod_cast hz
    have hs : S ⊆ Z := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hval, hv x hx, sub_self]⟩
    rw [Fintype.card_fun, Fintype.card_fin, mul_comm _ S.card] at hc
    exact hc.not_ge (((Nat.mul_le_mul_right _ (Finset.card_le_card hs)).trans hb).trans
      (Nat.mul_le_mul_right _ hP))
  intro x
  exact sub_eq_zero.mp ((hval x).symm.trans (by rw [hzero, map_zero]))

end RankKernel
