import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A full-support stationary pair for Suzuki's weighted commutator

All matrix indices here start at zero. The parameter of an affine variation is real,
while the entries of both perturbations are arbitrary complex numbers.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped ComplexConjugate Topology
open Filter

noncomputable section

namespace SuzukiMatrix

abbrev M := Matrix (Fin 3) (Fin 3) ℂ

def X : M := !![0, 0, 0; 0, 0, 1; 0, 0, 0]

def Y : M := !![0, 1, 0; 0, 0, 0; 1, 0, 0]

def D (d : ℝ) : M := !![(d : ℂ), 0, 0; 0, 1, 0; 0, 0, 1]

def T (d : ℝ) (P Q : M) : M := P * D d * Q - Q * D d * P

def frobSq (P : M) : ℝ := ∑ i, ∑ j, Complex.normSq (P i j)

/-- The entrywise formula for the trace of the conjugate transpose of P times Q. -/
def pairing (P Q : M) : ℂ := ∑ i, ∑ j, conj (P i j) * Q i j

def G (P Q : M) : ℝ := frobSq P * frobSq Q - Complex.normSq (pairing P Q)

def R (d : ℝ) (P Q : M) : ℝ := frobSq (T d P Q) / G P Q

def line (P U : M) (t : ℝ) : M := P + t • U

def vary (A P : M) : ℝ → M := line P (A * P + P * A)

theorem weight_diagonal (d : ℝ) : D d = Matrix.diagonal ![(d : ℂ), 1, 1] :=
  (Matrix.diagonal_vec3 (d : ℂ) 1 1).symm

theorem pairing_eq_trace (P Q : M) : pairing P Q = Matrix.trace (P.conjTranspose * Q) := by
  simp only [pairing, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def]
  exact Finset.sum_comm

theorem frobSq_eq_trace (P : M) : (frobSq P : ℂ) = Matrix.trace (P.conjTranspose * P) := by
  rw [← pairing_eq_trace]
  simp only [frobSq, pairing, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]

/-- The two ranges alone span the entire space. -/
theorem full_support (w : Fin 3 → ℂ) :
    ∃ u v : Fin 3 → ℂ, X.mulVec u + Y.mulVec v = w := by
  refine ⟨![0, 0, w 1], ![w 2, w 0, 0], ?_⟩
  funext i
  fin_cases i <;>
    simp only [Pi.add_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three] <;>
    simp [X, Y]

private theorem line_zero (P U : M) : line P U 0 = P := by
  simp [line]

private theorem base_T (d : ℝ) : T d X Y = !![0, 0, -1; 1, 0, 0; 0, 0, 0] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [T, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three] <;>
    simp [X, Y, D]

private theorem norms_XY : frobSq X = 1 ∧ frobSq Y = 2 ∧ pairing X Y = 0 := by
  norm_num [frobSq, pairing, X, Y, Fin.sum_univ_three]

theorem base_denominator : G X Y = 2 := by
  rw [G, norms_XY.1, norms_XY.2.1, norms_XY.2.2, Complex.normSq_zero, sub_zero, one_mul]

theorem base_numerator (d : ℝ) : frobSq (T d X Y) = 2 := by
  rw [base_T]
  norm_num [frobSq, Fin.sum_univ_three]

theorem base_value (d : ℝ) : R d X Y = 1 := by
  rw [R, base_numerator, base_denominator, div_self (by norm_num : (2 : ℝ) ≠ 0)]

/-! ## Real derivatives in arbitrary complex directions -/

private def EntryDeriv (F : ℝ → M) (U : M) (s : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun t => F t i j) (U i j) s

private theorem line_deriv (P U : M) (s : ℝ) : EntryDeriv (line P U) U s := by
  intro i j
  change HasDerivAt (fun t : ℝ => P i j + t • U i j) (U i j) s
  apply (hasDerivAt_const_add_iff (P i j)).mpr
  simpa only [one_smul] using (hasDerivAt_id' s).smul_const (U i j)

private theorem product_deriv {F H : ℝ → M} {U V : M} {s : ℝ}
    (hf : EntryDeriv F U s) (hh : EntryDeriv H V s) :
    EntryDeriv (fun t => F t * H t) (U * H s + F s * V) s := by
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum (A := fun k t => F t i k * H t k j) ?_
  intro k _
  exact (hf i k).mul (hh k j)

private def deltaT (d : ℝ) (U V : M) : M :=
  U * D d * Y + X * D d * V - (V * D d * X + Y * D d * U)

private theorem T_deriv (d : ℝ) (U V : M) :
    EntryDeriv (fun t => T d (line X U t) (line Y V t)) (deltaT d U V) 0 := by
  have hd : EntryDeriv (fun _ => D d) 0 0 := fun i j => hasDerivAt_const 0 (D d i j)
  have hx := line_deriv X U 0
  have hy := line_deriv Y V 0
  have hl := product_deriv (product_deriv hx hd) hy
  have hr := product_deriv (product_deriv hy hd) hx
  simp only [line_zero, mul_zero, add_zero] at hl hr
  intro i j
  exact (hl i j).sub (hr i j)

private def dSq (z w : ℂ) : ℝ := 2 * (z.re * w.re + z.im * w.im)

private theorem normSq_deriv {f : ℝ → ℂ} {w : ℂ} {s : ℝ} (hf : HasDerivAt f w s) :
    HasDerivAt (fun t => Complex.normSq (f t)) (dSq (f s) w) s := by
  have hr : HasDerivAt (fun t => (f t).re) w.re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf
  have hi : HasDerivAt (fun t => (f t).im) w.im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf
  simp only [Complex.normSq_apply]
  refine ((hr.fun_mul hr).fun_add (hi.fun_mul hi)).congr_deriv ?_
  unfold dSq
  ring

private def dFrob (P U : M) : ℝ := ∑ i, ∑ j, dSq (P i j) (U i j)

private theorem frob_deriv {F : ℝ → M} {U : M} {s : ℝ} (hf : EntryDeriv F U s) :
    HasDerivAt (fun t => frobSq (F t)) (dFrob (F s) U) s := by
  unfold frobSq dFrob
  refine HasDerivAt.fun_sum (A := fun i t => ∑ j, Complex.normSq (F t i j)) ?_
  intro i _
  refine HasDerivAt.fun_sum (A := fun j t => Complex.normSq (F t i j)) ?_
  intro j _
  exact normSq_deriv (hf i j)

private theorem pairing_deriv {F H : ℝ → M} {U V : M} {s : ℝ}
    (hf : EntryDeriv F U s) (hh : EntryDeriv H V s) :
    HasDerivAt (fun t => pairing (F t) (H t)) (pairing U (H s) + pairing (F s) V) s := by
  simp only [pairing, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum (A := fun i t => ∑ j, conj (F t i j) * H t i j) ?_
  intro i _
  refine HasDerivAt.fun_sum (A := fun j t => conj (F t i j) * H t i j) ?_
  intro j _
  have hc : HasDerivAt (fun t => conj (F t i j)) (conj (U i j)) s :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hf i j)
  exact hc.mul (hh i j)

/-- The common first derivative of the numerator and denominator. -/
def firstVariation (U V : M) : ℝ := 2 * (2 * (U 1 2).re + (V 2 0).re + (V 0 1).re)

private theorem dFrob_T (d : ℝ) (W : M) :
    dFrob (T d X Y) W = 2 * ((W 1 0).re - (W 0 2).re) := by
  rw [base_T]
  simp [dFrob, dSq, Fin.sum_univ_three]
  ring

private theorem delta_entries (d : ℝ) (U V : M) :
    deltaT d U V 1 0 = U 1 2 + V 2 0 ∧
    deltaT d U V 0 2 = -(V 0 1 + U 1 2) := by
  simp only [deltaT, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
  simp [D, X, Y]

theorem numerator_deriv (d : ℝ) (U V : M) :
    HasDerivAt (fun t => frobSq (T d (line X U t) (line Y V t))) (firstVariation U V) 0 := by
  refine (frob_deriv (T_deriv d U V)).congr_deriv ?_
  simp only [line_zero, dFrob_T, (delta_entries d U V).1, (delta_entries d U V).2,
    firstVariation, Complex.add_re, Complex.neg_re]
  ring

theorem denominator_deriv (U V : M) :
    HasDerivAt (fun t => G (line X U t) (line Y V t)) (firstVariation U V) 0 := by
  have hx := line_deriv X U 0
  have hy := line_deriv Y V 0
  have hn := (frob_deriv hx).mul (frob_deriv hy)
  have hp := normSq_deriv (pairing_deriv hx hy)
  refine (hn.sub hp).congr_deriv ?_
  simp only [line_zero, norms_XY.1, norms_XY.2.1, norms_XY.2.2]
  simp [dFrob, dSq, firstVariation, X, Y, Fin.sum_univ_three]
  ring

theorem denominator_positive_near_zero (U V : M) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < G (line X U t) (line Y V t) := by
  apply (denominator_deriv U V).continuousAt.tendsto.eventually_const_lt
  simp only [line_zero, base_denominator]
  norm_num

/-- Unrestricted stationarity of the quotient, in every real direction in the pair space. -/
theorem stationary (d : ℝ) (U V : M) :
    HasDerivAt (fun t => R d (line X U t) (line Y V t)) 0 0 := by
  have h0 : G (line X U 0) (line Y V 0) ≠ 0 := by
    rw [line_zero, line_zero, base_denominator]
    norm_num
  refine ((numerator_deriv d U V).div (denominator_deriv U V) h0).congr_deriv ?_
  simp only [line_zero, base_denominator, base_numerator]
  ring

/-! ## Exact gap on the permitted lines -/

/-- The three real diagonal entries and the one complex off-diagonal entry. -/
private def generator (a b c : ℝ) (z : ℂ) : M :=
  !![(a : ℂ), 0, 0; 0, (b : ℂ), z; 0, conj z, (c : ℂ)]

private theorem generator_form {d : ℝ} (hd : 1 < d) {A : M}
    (ha : A.IsHermitian) (hc : A * D d = D d * A) :
    A = generator (A 0 0).re (A 1 1).re (A 2 2).re (A 1 2) := by
  have hd' : (d : ℂ) ≠ 1 := by
    intro h
    exact hd.ne' (by simpa using congrArg Complex.re h)
  have vanish {w : ℂ} (h : w = (d : ℂ) * w) : w = 0 := by
    have hz : ((d : ℂ) - 1) * w = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hd')
  have h01 : A 0 1 = 0 := by
    apply vanish
    have h : (A * D d) 0 1 = (D d * A) 0 1 := congrArg (fun B : M => B 0 1) hc
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at h
    simpa [D] using h
  have h02 : A 0 2 = 0 := by
    apply vanish
    have h : (A * D d) 0 2 = (D d * A) 0 2 := congrArg (fun B : M => B 0 2) hc
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at h
    simpa [D] using h
  have h10 : A 1 0 = 0 := by rw [← ha.apply 1 0, h01, star_zero]
  have h20 : A 2 0 = 0 := by rw [← ha.apply 2 0, h02, star_zero]
  have h21 : A 2 1 = conj (A 1 2) := (ha.apply 2 1).symm
  have hdiag (i : Fin 3) : ((A i i).re : ℂ) = A i i :=
    Complex.conj_eq_iff_re.mp (ha.apply i i)
  refine (Matrix.eta_fin_three A).trans ?_
  unfold generator
  rw [h01, h02, h10, h20, h21, hdiag 0, hdiag 1, hdiag 2]

private def blockX (z : ℂ) (k : ℝ) : M :=
  !![0, 0, 0; 0, conj z, (k : ℂ); 0, 0, conj z]

private def blockY (z : ℂ) (l m : ℝ) : M :=
  !![0, (l : ℂ), z; z, 0, 0; (m : ℂ), 0, 0]

private theorem vary_X (a b c : ℝ) (z : ℂ) (t : ℝ) :
    vary (generator a b c z) X t = blockX ((t : ℂ) * z) (1 + t * (b + c)) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [vary, line, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      Matrix.mul_apply, Fin.sum_univ_three] <;>
    simp [generator, X, blockX]

private theorem vary_Y (a b c : ℝ) (z : ℂ) (t : ℝ) :
    vary (generator a b c z) Y t =
      blockY ((t : ℂ) * z) (1 + t * (a + b)) (1 + t * (a + c)) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [vary, line, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      Matrix.mul_apply, Fin.sum_univ_three] <;>
    simp [generator, Y, blockY, add_comm]

private theorem frob_entries (a b c e f g h i j : ℂ) :
    frobSq !![a, b, c; e, f, g; h, i, j] =
      (Complex.normSq a + Complex.normSq b + Complex.normSq c) +
      (Complex.normSq e + Complex.normSq f + Complex.normSq g) +
      (Complex.normSq h + Complex.normSq i + Complex.normSq j) := by
  simp [frobSq, Fin.sum_univ_three]

private theorem block_G (z : ℂ) (k l m : ℝ) :
    G (blockX z k) (blockY z l m) =
      (Complex.normSq z + k * k + Complex.normSq z) *
      (l * l + Complex.normSq z + Complex.normSq z + m * m) := by
  have hp : pairing (blockX z k) (blockY z l m) = 0 := by
    simp [pairing, blockX, blockY, Fin.sum_univ_three]
  rw [G, hp, Complex.normSq_zero, sub_zero]
  unfold blockX blockY
  rw [frob_entries, frob_entries]
  simp

private theorem block_T (d : ℝ) (z : ℂ) (k l m : ℝ) :
    T d (blockX z k) (blockY z l m) =
      !![0, -((l : ℂ) * conj z), -((l * k + Complex.normSq z : ℝ) : ℂ);
         ((Complex.normSq z + k * m : ℝ) : ℂ), 0, 0;
         conj z * (m : ℂ), 0, 0] := by
  have h₁ : conj z * z = (Complex.normSq z : ℂ) := Complex.normSq_eq_conj_mul_self.symm
  have h₂ : z * conj z = (Complex.normSq z : ℂ) := Complex.mul_conj z
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [T, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three] <;>
    simp [blockX, blockY, D, h₁, h₂]

/-- Keeping k, l, m and the complex entry independent avoids expanding the affine line. -/
private theorem block_gap (d : ℝ) (z : ℂ) (k l m : ℝ) :
    G (blockX z k) (blockY z l m) - frobSq (T d (blockX z k) (blockY z l m)) =
      Complex.normSq z * ((m - k) ^ 2 + (l - k) ^ 2 + 2 * Complex.normSq z) := by
  rw [block_G, block_T, frob_entries]
  simp only [Complex.normSq_zero, Complex.normSq_neg, Complex.normSq_mul,
    Complex.normSq_conj, Complex.normSq_ofReal]
  ring

/-- The coefficient depends on the modulus of the entire complex off-diagonal entry. -/
def gapCoefficient (A : M) : ℝ :=
  Complex.normSq (A 1 2) *
    (((A 0 0).re - (A 1 1).re) ^ 2 + ((A 0 0).re - (A 2 2).re) ^ 2 +
      2 * Complex.normSq (A 1 2))

private theorem generator_gap (d a b c : ℝ) (z : ℂ) (t : ℝ) :
    G (vary (generator a b c z) X t) (vary (generator a b c z) Y t) -
      frobSq (T d (vary (generator a b c z) X t) (vary (generator a b c z) Y t)) =
    t ^ 4 * (Complex.normSq z * ((a - b) ^ 2 + (a - c) ^ 2 + 2 * Complex.normSq z)) := by
  have hm : 1 + t * (a + c) - (1 + t * (b + c)) = t * (a - b) := by ring
  have hl : 1 + t * (a + b) - (1 + t * (b + c)) = t * (a - c) := by ring
  rw [vary_X, vary_Y, block_gap, hm, hl, Complex.normSq_mul, Complex.normSq_ofReal]
  ring

theorem allowed_gap {d : ℝ} (hd : 1 < d) {A : M}
    (ha : A.IsHermitian) (hc : A * D d = D d * A) (t : ℝ) :
    G (vary A X t) (vary A Y t) - frobSq (T d (vary A X t) (vary A Y t)) =
      t ^ 4 * gapCoefficient A := by
  refine (congrArg (fun B : M => G (vary B X t) (vary B Y t) -
    frobSq (T d (vary B X t) (vary B Y t))) (generator_form hd ha hc)).trans ?_
  exact generator_gap d (A 0 0).re (A 1 1).re (A 2 2).re (A 1 2) t

private theorem coeff_nonneg (A : M) : 0 ≤ gapCoefficient A := by
  have hz := Complex.normSq_nonneg (A 1 2)
  exact mul_nonneg hz
    (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg zero_le_two hz))

theorem allowed_nonincrease {d : ℝ} (hd : 1 < d) {A : M}
    (ha : A.IsHermitian) (hc : A * D d = D d * A) (t : ℝ)
    (hg : 0 < G (vary A X t) (vary A Y t)) :
    R d (vary A X t) (vary A Y t) ≤ R d X Y := by
  rw [base_value, R, div_le_iff₀ hg, one_mul, ← sub_nonneg, allowed_gap hd ha hc]
  have ht : 0 ≤ t ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    exact sq_nonneg _
  exact mul_nonneg ht (coeff_nonneg A)

theorem allowed_near_zero {d : ℝ} (hd : 1 < d) {A : M}
    (ha : A.IsHermitian) (hc : A * D d = D d * A) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < G (vary A X t) (vary A Y t) ∧
      R d (vary A X t) (vary A Y t) ≤ R d X Y := by
  refine (denominator_positive_near_zero (A * X + X * A) (A * Y + Y * A)).mono ?_
  intro t ht
  exact ⟨ht, allowed_nonincrease hd ha hc t ht⟩

/-- Away from the origin the loss is strict exactly when the generator mixes the last
two coordinates. -/
theorem allowed_equality_iff {d : ℝ} (hd : 1 < d) {A : M}
    (ha : A.IsHermitian) (hc : A * D d = D d * A) (t : ℝ)
    (hg : 0 < G (vary A X t) (vary A Y t)) :
    R d (vary A X t) (vary A Y t) = R d X Y ↔ t = 0 ∨ A 1 2 = 0 := by
  have hcoeff : gapCoefficient A = 0 ↔ A 1 2 = 0 := by
    constructor
    · intro he
      by_contra hz
      have hp := Complex.normSq_pos.mpr hz
      have hpos : 0 < gapCoefficient A := mul_pos hp
        (add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _))
          (mul_pos (by norm_num : (0 : ℝ) < 2) hp))
      exact hpos.ne' he
    · intro hz
      simp [gapCoefficient, hz]
  have ht : t ^ 4 = 0 ↔ t = 0 := by
    constructor
    · intro he
      by_contra h
      exact pow_ne_zero 4 h he
    · intro he
      norm_num [he]
  rw [base_value, R, div_eq_iff hg.ne', one_mul, eq_comm, ← sub_eq_zero,
    allowed_gap hd ha hc, mul_eq_zero, ht, hcoeff]

/-! ## Second derivative of the quotient -/

private theorem generator_smooth (a b c : ℝ) (z : ℂ) :
    ContDiff ℝ 2 (fun t =>
      G (vary (generator a b c z) X t) (vary (generator a b c z) Y t)) := by
  simp only [vary_X, vary_Y, block_G, Complex.normSq_mul, Complex.normSq_ofReal]
  fun_prop

/-- Differentiate only where the denominator is positive. The vanishing of the first
two derivatives of the gap then removes every term from the second quotient derivative. -/
private theorem quotient_second {f g : ℝ → ℝ} {c : ℝ}
    (he : ∀ t, g t - f t = t ^ 4 * c) (hg : ContDiff ℝ 2 g) (h0 : 0 < g 0) :
    HasDerivAt (deriv (fun t => f t / g t)) 0 0 := by
  have hg' : Differentiable ℝ g :=
    ((contDiff_succ_iff_deriv (n := 1) (f := g)).mp hg).1
  have hg'' : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  let p (t : ℝ) := t ^ 4 * c
  let q (t : ℝ) := 4 * t ^ 3 * c
  have hp (s : ℝ) : HasDerivAt p (q s) s := by
    simpa [p, q] using (hasDerivAt_pow 4 s).mul_const c
  have hq : HasDerivAt q 0 0 := by
    simpa [q] using ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (4 : ℝ)).mul_const c
  have hf : f = fun t => g t - p t := by
    funext t
    change f t = g t - t ^ 4 * c
    rw [← he t]
    ring
  rw [hf]
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < g t :=
    hg.continuous.continuousAt.tendsto.eventually_const_lt h0
  have hd : deriv (fun t => (g t - p t) / g t) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => ((deriv g t - q t) * g t - (g t - p t) * deriv g t) / g t ^ 2) := by
    refine hpos.mono ?_
    intro t ht
    have h := (hg' t).hasDerivAt
    exact ((h.sub (hp t)).div h ht.ne').deriv
  have h₁ := (hg' 0).hasDerivAt
  have h₂ := (hg'' 0).hasDerivAt
  have hn := ((h₂.sub hq).mul h₁).sub ((h₁.sub (hp 0)).mul h₂)
  have hdiv := hn.div (h₁.pow 2) (show g 0 ^ 2 ≠ 0 from pow_ne_zero 2 h0.ne')
  refine HasDerivAt.congr_of_eventuallyEq ?_ hd
  refine hdiv.congr_deriv ?_
  simp [p, q, h0.ne']
  ring

/-- The ordinary real second derivative exists and vanishes on every permitted line. -/
theorem allowed_second_deriv {d : ℝ} (hd : 1 < d) {A : M}
    (ha : A.IsHermitian) (hc : A * D d = D d * A) :
    HasDerivAt (deriv (fun t => R d (vary A X t) (vary A Y t))) 0 0 := by
  refine quotient_second
    (f := fun t => frobSq (T d (vary A X t) (vary A Y t)))
    (g := fun t => G (vary A X t) (vary A Y t))
    (c := gapCoefficient A) (allowed_gap hd ha hc) ?_ ?_
  · rw [generator_form hd ha hc]
    exact generator_smooth _ _ _ _
  · simp only [vary, line_zero, base_denominator]
    norm_num

/-- In dimension three the positive full-support stationary pair has no allowed direction
with strictly positive second derivative. -/
theorem counterexample (d : ℝ) (hd : 1 < d) :
    (∀ w : Fin 3 → ℂ, ∃ u v : Fin 3 → ℂ, X.mulVec u + Y.mulVec v = w) ∧
    0 < G X Y ∧ R d X Y = 1 ∧
    (∀ U V : M, HasDerivAt (fun t => R d (line X U t) (line Y V t)) 0 0) ∧
    ¬ ∃ A : M, A.IsHermitian ∧ A * D d = D d * A ∧
      0 < deriv (deriv (fun t => R d (vary A X t) (vary A Y t))) 0 := by
  refine ⟨full_support, ?_, base_value d, stationary d, ?_⟩
  · rw [base_denominator]
    norm_num
  · rintro ⟨A, ha, hc, hpos⟩
    exact (ne_of_gt hpos) (allowed_second_deriv hd ha hc).deriv

#print axioms weight_diagonal
#print axioms pairing_eq_trace
#print axioms frobSq_eq_trace
#print axioms full_support
#print axioms base_denominator
#print axioms base_numerator
#print axioms base_value
#print axioms numerator_deriv
#print axioms denominator_deriv
#print axioms denominator_positive_near_zero
#print axioms stationary
#print axioms allowed_gap
#print axioms allowed_nonincrease
#print axioms allowed_near_zero
#print axioms allowed_equality_iff
#print axioms allowed_second_deriv
#print axioms counterexample

end SuzukiMatrix

end

#print axioms SuzukiMatrix.M
#print axioms SuzukiMatrix.X
#print axioms SuzukiMatrix.Y
#print axioms SuzukiMatrix.D
#print axioms SuzukiMatrix.T
#print axioms SuzukiMatrix.frobSq
#print axioms SuzukiMatrix.pairing
#print axioms SuzukiMatrix.G
#print axioms SuzukiMatrix.R
#print axioms SuzukiMatrix.line
#print axioms SuzukiMatrix.vary
#print axioms SuzukiMatrix.firstVariation
#print axioms SuzukiMatrix.gapCoefficient
