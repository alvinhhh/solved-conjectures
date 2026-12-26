import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sigma
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! The equalizing parameters for a prescribed type of subset sum. -/

open Finset

noncomputable section
namespace EuclidExact

variable {p k q : ℕ} {b : Fin p → ℕ}

def d (k : ℕ) (b : Fin p → ℕ) (i : Fin p) : ℝ := k - 2 * (b i : ℝ) - 1
def D (k : ℕ) (b : Fin p → ℕ) : ℝ := ∑ i, d k b i
def H (k : ℕ) (b : Fin p → ℕ) : ℝ := D k b * ∑ i, 1 / d k b i
def den (k : ℕ) (b : Fin p → ℕ) : ℝ := H k b - ((p : ℝ) - 2)^2
def A (k : ℕ) (b : Fin p → ℕ) (i : Fin p) : ℝ := 4 * D k b / (d k b i * den k b)

/-- At t = 1 these coordinates give the barycentre. At t = q they give the offsets. -/
def x (k : ℕ) (b : Fin p → ℕ) (t : ℝ) (i : Fin p) : ℝ :=
  (1 - ((p : ℝ) - 2*t) * d k b i / D k b) / 2

def B (k : ℕ) (b : Fin p → ℕ) (t : ℝ) : ℝ :=
  (H k b - ((p : ℝ) - 2*t)^2) / den k b

def copies (q : ℕ) (b : Fin p → ℕ) (i : Fin p) : ℕ := (p-2) * b i + (q-1)

structure Valid (k q : ℕ) (b : Fin p → ℕ) : Prop where
  lower : 2 ≤ q
  upper : q + 2 ≤ p
  mass : (∑ i, b i) + q = k
  pos : ∀ i, 0 < d k b i

namespace Valid

variable (h : Valid k q b)
include h

theorem size : 4 ≤ p := by have := h.lower; have := h.upper; omega

theorem D_pos : 0 < D k b := by
  have hp := h.size
  exact sum_pos (fun i _ => h.pos i) ⟨⟨0, by omega⟩, mem_univ _⟩

theorem D_eq : D k b = ((p : ℝ) - 2) * k + 2*q - p := by
  have hm : (∑ i, (b i : ℝ)) + q = k := by exact_mod_cast h.mass
  unfold D d
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_const, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  linear_combination -2 * hm

theorem H_ge : (p : ℝ)^2 ≤ H k b := by
  have hc := sq_sum_div_le_sum_sq_div univ (fun _ : Fin p => (1 : ℝ))
    (g := d k b) (fun i _ => h.pos i)
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_one, one_pow] at hc
  unfold H
  rw [mul_comm]
  exact (div_le_iff₀ h.D_pos).mp hc

theorem den_pos : 0 < den k b := by
  have hp : (4 : ℝ) ≤ p := by exact_mod_cast h.size
  unfold den
  linarith only [hp, h.H_ge]

theorem A_pos (i : Fin p) : 0 < A k b i :=
  div_pos (mul_pos (by norm_num) h.D_pos) (mul_pos (h.pos i) h.den_pos)

theorem sum_x (t : ℝ) : (∑ i, x k b t i) = t := by
  unfold x
  rw [← sum_div, sum_sub_distrib, ← sum_div, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  change ((p : ℝ) * 1 - ((p : ℝ) - 2*t) * D k b / D k b) / 2 = t
  rw [mul_div_cancel_right₀ _ h.D_pos.ne']
  ring

theorem offset (i : Fin p) : (k : ℝ) * x k b 1 i - b i = x k b q i := by
  unfold x
  have hd := h.D_pos.ne'
  field_simp
  rw [h.D_eq, d]
  ring

theorem copies_eq (i : Fin p) : (copies q b i : ℝ) = D k b * x k b 1 i := by
  have hp : 2 ≤ p := by have := h.size; omega
  have hq : 1 ≤ q := by have := h.lower; omega
  unfold copies x
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp, Nat.cast_sub hq, Nat.cast_one, Nat.cast_ofNat]
  have hd := h.D_pos.ne'
  field_simp
  rw [h.D_eq, d]
  ring

theorem capacity (i : Fin p) : b i + 1 ≤ copies q b i := by
  unfold copies
  have hp : 1 ≤ p - 2 := by have := h.size; omega
  have hq := h.lower
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ hp) (by omega)

theorem theta_pos (i : Fin p) : 0 < x k b 1 i := by
  have hn : 0 < (copies q b i : ℝ) := by
    exact_mod_cast (show 0 < copies q b i by have := h.capacity i; omega)
  rw [h.copies_eq] at hn
  exact pos_of_mul_pos_right hn h.D_pos.le

theorem copies_total : ((∑ i, copies q b i : ℕ) : ℝ) = D k b := by
  rw [Nat.cast_sum]
  simp_rw [h.copies_eq]
  rw [← mul_sum, h.sum_x, mul_one]

theorem constant (t : ℝ) (i : Fin p) :
    A k b i * (1 - 2*x k b t i) = 4*((p : ℝ)-2*t) / den k b := by
  have hd := h.D_pos.ne'
  have hi := (h.pos i).ne'
  have hu := h.den_pos.ne'
  unfold A x
  field_simp
  ring

theorem weighted_base (t : ℝ) :
    (∑ i, A k b i * x k b t i * (1 - x k b t i)) = B k b t := by
  have hd := h.D_pos.ne'
  have hu := h.den_pos.ne'
  have term (i : Fin p) : A k b i * x k b t i * (1 - x k b t i) =
      (D k b * (1 / d k b i) - (((p : ℝ)-2*t)^2 / D k b) * d k b i) / den k b := by
    have hi := (h.pos i).ne'
    unfold A x
    field_simp
    ring
  simp_rw [term]
  rw [← sum_div, sum_sub_distrib, ← mul_sum, ← mul_sum]
  change (H k b - (((p : ℝ)-2*t)^2 / D k b) * D k b) / den k b = _
  rw [div_mul_cancel₀ _ hd]
  rfl

theorem theta_base : (∑ i, A k b i * x k b 1 i * (1 - x k b 1 i)) = 1 := by
  rw [h.weighted_base, B, mul_one]
  exact div_self h.den_pos.ne'

theorem theta_moment :
    (∑ i, A k b i * x k b 1 i) = 2 - 4*((p : ℝ)-2*1) / den k b := by
  let c := 4*((p : ℝ)-2*1) / den k b
  have term (i : Fin p) : A k b i * x k b 1 i =
      2 * (A k b i * x k b 1 i * (1 - x k b 1 i)) - c * x k b 1 i := by
    change _ = _ - (4*((p : ℝ)-2*1) / den k b) * _
    rw [← h.constant 1 i]
    ring
  rw [sum_congr rfl (fun i _ => term i)]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, h.theta_base, h.sum_x, mul_one, mul_one]
  simp only [c, mul_one]

end Valid
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : Fin p → E}

def G (k : ℕ) (b : Fin p → ℕ) (i j : Fin p) : ℝ :=
  (if i = j then A k b i else 0) + (1 - A k b i / 2) - A k b j / 2

def Gram (k : ℕ) (b : Fin p → ℕ) (v : Fin p → E) : Prop :=
  ∀ i j, ⟪v i, v j⟫ = G k b i j

def synth (v : Fin p → E) (f : Fin p → ℝ) : E := ∑ i, f i • v i

theorem gram_row (k : ℕ) (b : Fin p → ℕ) (i : Fin p) (f : Fin p → ℝ) :
    (∑ j, G k b i j * f j) =
    A k b i * f i + (1 - A k b i / 2) * (∑ j, f j) - (∑ j, A k b j * f j) / 2 := by
  unfold G
  have hrow (j : Fin p) :
      ((if i = j then A k b i else 0) + (1 - A k b i / 2) - A k b j / 2) * f j =
        (if i = j then A k b i * f j else 0) + (1 - A k b i / 2) * f j - A k b j * f j / 2 := by
    split <;> ring
  rw [sum_congr rfl (fun j _ => hrow j), sum_sub_distrib, sum_add_distrib,
    ← mul_sum, ← sum_div]
  simp

theorem Valid.gram_theta (h : Valid k q b) (i : Fin p) :
    (∑ j, G k b i j * x k b 1 j) = 0 := by
  rw [gram_row, h.sum_x, h.theta_moment]
  linear_combination -1/2 * h.constant 1 i

theorem Gram.unit (g : Gram k b v) (i : Fin p) : ‖v i‖ = 1 := by
  have hv := g i i
  rw [real_inner_self_eq_norm_sq, G, ite_eq_left rfl] at hv
  nlinarith [norm_nonneg (v i)]

theorem Gram.row (g : Gram k b v) (i : Fin p) (f : Fin p → ℝ) :
    ⟪v i, synth v f⟫ = ∑ j, G k b i j * f j := by
  rw [synth, inner_sum]
  exact sum_congr rfl fun j _ => by rw [real_inner_smul_right, g, mul_comm]

theorem Gram.centered (g : Gram k b v) (h : Valid k q b) : synth v (x k b 1) = 0 := by
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  change ⟪∑ i, x k b 1 i • v i, synth v (x k b 1)⟫ = 0
  rw [sum_inner]
  exact sum_eq_zero fun i _ => by rw [real_inner_smul_left, g.row, h.gram_theta, mul_zero]

theorem Gram.energy_zero (g : Gram k b v) (f : Fin p → ℝ) (hf : ∑ i, f i = 0) :
    ‖synth v f‖ ^ 2 = ∑ i, A k b i * (f i)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪∑ i, f i • v i, synth v f⟫ = _
  rw [sum_inner]
  let C := (∑ j, A k b j * f j) / 2
  have term (i : Fin p) : ⟪f i • v i, synth v f⟫ = A k b i * (f i)^2 - f i * C := by
    rw [real_inner_smul_left, g.row, gram_row, hf]
    unfold C
    ring
  simp_rw [term]
  rw [sum_sub_distrib, ← sum_mul, hf, zero_mul, sub_zero]

theorem Gram.shift (g : Gram k b v) (h : Valid k q b) (t : Fin p → ℝ) (c : ℝ) :
    synth v (fun i => t i - c * x k b 1 i) = synth v t := by
  have hc := g.centered h
  unfold synth at *
  simp_rw [sub_smul, mul_smul]
  rw [sum_sub_distrib, ← smul_sum, hc, smul_zero, sub_zero]

theorem Gram.energy (g : Gram k b v) (h : Valid k q b) (t : Fin p → ℝ) :
    ‖synth v t‖ ^ 2 = ∑ i, A k b i * (t i - (∑ j, t j) * x k b 1 i)^2 := by
  have hz : ∑ i, (t i - (∑ j, t j) * x k b 1 i) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, h.sum_x, mul_one, sub_self]
  exact (congrArg (fun z : E => ‖z‖ ^ 2) (g.shift h t (∑ j, t j))).symm.trans
    (g.energy_zero _ hz)

theorem Gram.kernel (g : Gram k b v) (h : Valid k q b) (t : Fin p → ℝ) :
    synth v t = 0 ↔ ∀ i, t i = (∑ j, t j) * x k b 1 i := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, g.energy h,
    sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (h.A_pos i).le (sq_nonneg _))]
  simp only [mem_univ, forall_true_left]
  exact forall_congr' fun i => by simp [(h.A_pos i).ne', sub_eq_zero]

theorem Valid.expand (h : Valid k q b) (y : Fin p → ℝ) (hy : ∑ i, y i = q) :
    (∑ i, A k b i * (y i - x k b q i)^2) =
    B k b q + ∑ i, A k b i * y i * (y i - 1) := by
  let c := 4*((p : ℝ)-2*q) / den k b
  have term (i : Fin p) : A k b i * (y i - x k b q i)^2 =
      A k b i * x k b q i * (1 - x k b q i) + A k b i * y i * (y i - 1) +
      c * (y i - x k b q i) := by
    unfold c
    rw [← h.constant q i]
    ring
  simp_rw [term]
  rw [sum_add_distrib, sum_add_distrib, h.weighted_base, ← mul_sum, sum_sub_distrib,
    h.sum_x, hy, sub_self, mul_zero, add_zero]

theorem Gram.weighted (g : Gram k b v) (h : Valid k q b) (y : Fin p → ℝ)
    (hy : ∑ i, y i = q) :
    ‖synth v (fun i => (b i : ℝ) + y i)‖ ^ 2 = ∑ i, A k b i * (y i - x k b q i)^2 := by
  have hm : (∑ i, (b i : ℝ)) + q = k := by exact_mod_cast h.mass
  rw [g.energy h, sum_add_distrib, hy, hm]
  refine sum_congr rfl fun i _ => ?_
  rw [← h.offset i]
  ring

theorem int_gap (m : ℤ) : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
  rcases le_or_gt m 0 with hm | hm
  · have hc : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    exact mul_nonneg_of_nonpos_of_nonpos hc (by linarith)
  · have hc : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    exact mul_nonneg (by linarith) (by linarith)

theorem Gram.integer_exact (g : Gram k b v) (h : Valid k q b) (y : Fin p → ℤ)
    (hy : ∑ i, y i = q) :
    ‖synth v (fun i => (b i : ℝ) + y i)‖ ^ 2 =
    B k b q + ∑ i, A k b i * (y i : ℝ) * ((y i : ℝ) - 1) := by
  have hr : ∑ i, (y i : ℝ) = q := by exact_mod_cast hy
  exact (g.weighted h _ hr).trans (h.expand _ hr)

theorem Gram.integer_minimum (g : Gram k b v) (h : Valid k q b) (y : Fin p → ℤ)
    (hy : ∑ i, y i = q) :
    B k b q ≤ ‖synth v (fun i => (b i : ℝ) + y i)‖ ^ 2 ∧
    (‖synth v (fun i => (b i : ℝ) + y i)‖ ^ 2 = B k b q ↔
      ∀ i, y i = 0 ∨ y i = 1) := by
  rw [g.integer_exact h y hy]
  have hn (i : Fin p) : 0 ≤ A k b i * (y i : ℝ) * ((y i : ℝ) - 1) := by
    rw [mul_assoc]
    exact mul_nonneg (h.A_pos i).le (int_gap _)
  refine ⟨le_add_of_nonneg_right (sum_nonneg fun i _ => hn i), ?_⟩
  rw [add_eq_left, sum_eq_zero_iff_of_nonneg (fun i _ => hn i)]
  simp only [mem_univ, forall_true_left]
  exact forall_congr' fun i => by simp [(h.A_pos i).ne', sub_eq_zero]

/-- The weighted coordinate vectors, translated by their barycentre, lie in a
hyperplane of dimension p-1. An orthonormal basis supplies the requested Euclidean space. -/
theorem Valid.realization (h : Valid k q b) :
    ∃ v : Fin p → EuclideanSpace ℝ (Fin (p-1)), Gram k b v := by
  let u : Fin p → EuclideanSpace ℝ (Fin p) :=
    fun i => EuclideanSpace.single i (Real.sqrt (A k b i))
  let w := synth u (x k b 1)
  have huu (i j : Fin p) : ⟪u i, u j⟫ = if i = j then A k b i else 0 := by
    unfold u
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
    by_cases hij : i = j
    · subst j
      simp [← sq, Real.sq_sqrt (h.A_pos i).le]
    · simp [hij]
  have huw (i : Fin p) : ⟪u i, w⟫ = A k b i * x k b 1 i := by
    unfold w synth
    rw [inner_sum]
    simp_rw [real_inner_smul_right, huu, mul_ite, mul_zero]
    simp [mul_comm]
  have hww : ⟪w, w⟫ = (∑ i, A k b i * x k b 1 i) - 1 := by
    change ⟪∑ i, x k b 1 i • u i, w⟫ = _
    rw [sum_inner]
    suffices (∑ i, ⟪x k b 1 i • u i, w⟫) = (∑ i, A k b i * x k b 1 i) -
        (∑ i, A k b i * x k b 1 i * (1 - x k b 1 i)) by rw [this, h.theta_base]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, huw]
    ring
  have hg : Gram k b (fun i => u i - w) := by
    intro i j
    rw [inner_sub_left, inner_sub_right, inner_sub_right, huu, huw, real_inner_comm (u j) w,
      huw, hww, h.theta_moment, G]
    linear_combination 1/2 * h.constant 1 i + 1/2 * h.constant 1 j
  let L : Module.Dual ℝ (EuclideanSpace ℝ (Fin p)) :=
    { toFun := fun z => ∑ i, z i / Real.sqrt (A k b i)
      map_add' := by
        intro z z'
        simp only [PiLp.add_apply, add_div, sum_add_distrib]
      map_smul' := by
        intro r z
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, mul_div_assoc, mul_sum] }
  have hu (i : Fin p) : L (u i) = 1 := by
    change (∑ j, u i j / Real.sqrt (A k b j)) = 1
    rw [sum_eq_single i]
    · simpa [u] using div_self (Real.sqrt_pos.mpr (h.A_pos i)).ne'
    · intro j _ hji
      simp [u, hji]
    · simp
  have hw : L w = 1 := by
    unfold w synth
    rw [map_sum]
    simp_rw [map_smul, hu, smul_eq_mul, mul_one]
    exact h.sum_x 1
  have hn : L ≠ 0 := by
    intro hz
    rw [hz, LinearMap.zero_apply] at hw
    exact zero_ne_one hw
  have hr := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [finrank_euclideanSpace_fin] at hr
  have he : Module.finrank ℝ (LinearMap.ker L) = p - 1 := by omega
  let e := ((stdOrthonormalBasis ℝ (LinearMap.ker L)).reindex (finCongr he)).repr
  let z : Fin p → LinearMap.ker L := fun i =>
    ⟨u i - w, by rw [LinearMap.mem_ker, map_sub, hu, hw, sub_self]⟩
  refine ⟨fun i => e (z i), fun i j => ?_⟩
  rw [e.inner_map_map]
  exact hg i j


/-- The multiplicities in a set of labelled indices. -/
def counts {ι : Type*} (f : ι → Fin p) (S : Finset ι) (i : Fin p) : ℕ :=
  (S.filter fun a => f a = i).card

theorem counts_total {ι : Type*} (f : ι → Fin p) (S : Finset ι) :
    ∑ i, counts f S i = S.card := by
  simpa [counts] using S.sum_fiberwise f (fun _ => (1 : ℕ))

theorem counts_sum {ι : Type*} (f : ι → Fin p) (S : Finset ι) (v : Fin p → E) :
    ∑ a ∈ S, v (f a) = synth v (fun i => (counts f S i : ℝ)) := by
  rw [← sum_fiberwise_of_maps_to' (t := univ) (g := f) (fun i _ => mem_univ (f i)) v]
  simp only [synth, counts, sum_const, Nat.cast_smul_eq_nsmul]

theorem Gram.count_minimum (g : Gram k b v) (h : Valid k q b) (t : Fin p → ℕ)
    (ht : ∑ i, t i = k) :
    B k b q ≤ ‖synth v (fun i => (t i : ℝ))‖ ^ 2 ∧
    (‖synth v (fun i => (t i : ℝ))‖ ^ 2 = B k b q ↔
      ∀ i, t i = b i ∨ t i = b i + 1) := by
  let y : Fin p → ℤ := fun i => (t i : ℤ) - b i
  have hy : ∑ i, y i = q := by
    unfold y
    rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, ht]
    have hm := h.mass
    omega
  have he : (fun i => (b i : ℝ) + (y i : ℝ)) = (fun i => (t i : ℝ)) := by
    funext i
    simp [y]
  have Hm := g.integer_minimum h y hy
  rw [he] at Hm
  refine ⟨Hm.1, Hm.2.trans (forall_congr' fun i => ?_)⟩
  unfold y
  omega

theorem Gram.selection {ι : Type*} (g : Gram k b v) (h : Valid k q b)
    (f : ι → Fin p) (S : Finset ι) (hS : S.card = k) :
    B k b q ≤ ‖∑ a ∈ S, v (f a)‖ ^ 2 ∧
    (‖∑ a ∈ S, v (f a)‖ ^ 2 = B k b q ↔
      ∀ i, counts f S i = b i ∨ counts f S i = b i + 1) := by
  rw [counts_sum]
  exact g.count_minimum h _ ((counts_total f S).trans hS)

/-- Each copy has its own index, even when the vectors coincide. -/
abbrev Index (q : ℕ) (b : Fin p → ℕ) := Σ i, Fin (copies q b i)

theorem Valid.length (h : Valid k q b) :
    (Fintype.card (Index q b) : ℝ) = ((p : ℝ) - 2) * k + 2*q - p := by
  simp only [Index, Fintype.card_sigma, Fintype.card_fin]
  exact h.copies_total.trans h.D_eq

theorem Gram.zero_sum (g : Gram k b v) (h : Valid k q b) :
    (∑ a : Index q b, v a.1) = 0 := by
  rw [Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin]
  have hz := g.centered h
  unfold synth at hz
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ, h.copies_eq, mul_smul]
  rw [← smul_sum, hz, smul_zero]

theorem feasible {c t : Fin p → ℕ} (ht : ∀ i, t i ≤ c i) :
    ∃ S : Finset (Σ i, Fin (c i)), counts Sigma.fst S = t := by
  have he (i : Fin p) : ∃ T : Finset (Fin (c i)), T.card = t i := by
    obtain ⟨T, _, hT⟩ := exists_subset_card_eq
      (s := (univ : Finset (Fin (c i)))) (n := t i) (by simpa using ht i)
    exact ⟨T, hT⟩
  choose T hT using he
  refine ⟨univ.sigma T, ?_⟩
  funext i
  unfold counts
  rw [card_eq_sum_ones, sum_filter, sum_sigma, sum_eq_single i]
  · simp [hT]
  · intro j _ hji
    simp [hji]
  · simp

theorem Valid.binary_selection (h : Valid k q b) (Y : Finset (Fin p)) (hY : Y.card = q) :
    ∃ S : Finset (Index q b), S.card = k ∧
      ∀ i, counts Sigma.fst S i = b i + if i ∈ Y then 1 else 0 := by
  let t : Fin p → ℕ := fun i => b i + if i ∈ Y then 1 else 0
  have ht (i : Fin p) : t i ≤ copies q b i := by
    unfold t
    have := h.capacity i
    split <;> omega
  obtain ⟨S, hs⟩ := feasible ht
  refine ⟨S, ?_, fun i => congrFun hs i⟩
  rw [← counts_total Sigma.fst S, hs]
  unfold t
  rw [sum_add_distrib]
  simpa [hY] using h.mass

theorem Gram.attained (g : Gram k b v) (h : Valid k q b) :
    IsLeast {r : ℝ | ∃ S : Finset (Index q b), S.card = k ∧
      ‖∑ a ∈ S, v a.1‖ ^ 2 = r} (B k b q) := by
  obtain ⟨Y, _, hY⟩ := exists_subset_card_eq (s := (univ : Finset (Fin p))) (n := q)
    (by rw [card_univ, Fintype.card_fin]; have := h.upper; omega)
  obtain ⟨S, hS, hc⟩ := h.binary_selection Y hY
  refine ⟨⟨S, hS, (g.selection h Sigma.fst S hS).2.mpr ?_⟩, ?_⟩
  · intro i
    rw [hc i]
    split <;> simp
  · rintro _ ⟨T, hT, rfl⟩
    exact (g.selection h Sigma.fst T hT).1

theorem Valid.construction (h : Valid k q b) :
    ∃ v : Fin p → EuclideanSpace ℝ (Fin (p-1)), Gram k b v ∧
      (∀ i, ‖v i‖ = 1) ∧ (∑ a : Index q b, v a.1) = 0 ∧
      IsLeast {r : ℝ | ∃ S : Finset (Index q b), S.card = k ∧
        ‖∑ a ∈ S, v a.1‖ ^ 2 = r} (B k b q) := by
  obtain ⟨v, g⟩ := h.realization
  exact ⟨v, g, g.unit, g.zero_sum h, g.attained h⟩


/-- The integer quotient fixes the two adjacent possible balanced counts. -/
def Balanced (b : Fin p → ℕ) (a : ℕ) : Prop := ∀ i, b i = a ∨ b i = a + 1

def cut (k a : ℕ) : ℝ := (k : ℝ) - 2*a - 1

def R (p t : ℕ) : ℝ := t * ((p : ℝ) - t) / ((p : ℝ) - 1)

def score (p k q a j : ℕ) : ℝ :=
  1 + (R p q - 1) / (1 + R p j / (cut k a * (cut k a - 2)))

def balancedH (p k a j : ℕ) : ℝ :=
  (p : ℝ)^2 + 4*j*((p : ℝ)-j) / (cut k a * (cut k a - 2))

def remainderTerm (k : ℕ) (b : Fin p → ℕ) (a : ℕ) (i : Fin p) : ℝ :=
  (4 / (d k b i * cut k a * (cut k a - 2))) *
    (((b i : ℝ) - a) * ((b i : ℝ) - a - 1))

variable {a j : ℕ}

/-- The secant through consecutive integer counts gives a nonnegative exact remainder. -/
theorem Valid.remainder_spec (h : Valid k q b) (hc : 2 < cut k a) (i : Fin p) :
    0 ≤ remainderTerm k b a i ∧
    (remainderTerm k b a i = 0 ↔ b i = a ∨ b i = a + 1) := by
  have he : 0 < 4 / (d k b i * cut k a * (cut k a - 2)) :=
    div_pos (by norm_num) (mul_pos (mul_pos (h.pos i) (by linarith)) (by linarith))
  have hz := int_gap ((b i : ℤ) - a)
  push_cast at hz
  refine ⟨mul_nonneg he.le hz, ?_⟩
  unfold remainderTerm
  rw [mul_eq_zero, or_iff_right he.ne', mul_eq_zero, sub_eq_zero, sub_eq_zero,
    sub_eq_iff_eq_add', Nat.cast_inj]
  norm_cast

theorem Valid.H_split (h : Valid k q b) (hm : p*a+j+q = k) (hc : 2 < cut k a) :
    H k b = balancedH p k a j + D k b * ∑ i, remainderTerm k b a i := by
  have hab : (∑ i, b i) = p*a+j := Nat.add_right_cancel (h.mass.trans hm.symm)
  have hab' : (∑ i, (b i : ℝ)) = (p : ℝ)*a+j := by exact_mod_cast hab
  have hd : D k b = (p : ℝ) * cut k a - 2 * j := by
    unfold D d cut
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_const, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, hab']
    ring
  have hc0 : 0 < cut k a := by linarith
  have hc2 : 0 < cut k a - 2 := by linarith
  have hline (i : Fin p) : 1 / d k b i =
      (1 / cut k a + (2 / (cut k a * (cut k a - 2))) * ((b i : ℝ) - a)) +
        remainderTerm k b a i := by
    have hi := h.pos i
    unfold remainderTerm
    field_simp
    unfold d cut
    ring
  unfold H
  rw [sum_congr rfl (fun i _ => hline i), sum_add_distrib, mul_add]
  congr 1
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, hab', hd]
  unfold balancedH
  field_simp
  ring

theorem Valid.H_minimum (h : Valid k q b) (hm : p*a+j+q = k) (hc : 2 < cut k a) :
    balancedH p k a j ≤ H k b ∧ (H k b = balancedH p k a j ↔ Balanced b a) := by
  have hn (i : Fin p) := (h.remainder_spec hc i).1
  rw [h.H_split hm hc]
  refine ⟨le_add_of_nonneg_right (mul_nonneg h.D_pos.le (sum_nonneg fun i _ => hn i)), ?_⟩
  rw [add_eq_left, mul_eq_zero, or_iff_right h.D_pos.ne',
    sum_eq_zero_iff_of_nonneg (fun i _ => hn i)]
  simp only [mem_univ, forall_true_left]
  exact forall_congr' fun i => (h.remainder_spec hc i).2

theorem Valid.B_fraction (h : Valid k q b) : B k b q =
    1 + (4 * ((q : ℝ)-1) * ((p : ℝ)-q-1)) / den k b := by
  have hd := h.den_pos
  unfold B
  field_simp
  unfold den
  ring

theorem score_fraction (hp : 4 ≤ p) (k q a j : ℕ) : score p k q a j =
    1 + (4 * ((q : ℝ)-1) * ((p : ℝ)-q-1)) / (balancedH p k a j - ((p : ℝ)-2)^2) := by
  have hp' : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hd : balancedH p k a j - ((p : ℝ)-2)^2 =
      (4 * ((p : ℝ)-1)) * (1 + R p j / (cut k a * (cut k a - 2))) := by
    have hR : 4 * ((p : ℝ)-1) * R p j = 4*j*((p : ℝ)-j) := by
      unfold R
      field_simp
    unfold balancedH
    rw [mul_add, ← mul_div_assoc, hR]
    ring
  have hn : 4 * ((q : ℝ)-1) * ((p : ℝ)-q-1) = 4 * ((p : ℝ)-1) * (R p q - 1) := by
    unfold R
    field_simp
    ring
  rw [hd, hn, mul_div_mul_left _ _ (show 4 * ((p : ℝ)-1) ≠ 0 by positivity)]
  rfl

theorem Valid.balanced_bound (h : Valid k q b) (hm : p*a+j+q = k)
    (hj : j ≤ p) (hc : 2 < cut k a) :
    B k b q ≤ score p k q a j ∧ (B k b q = score p k q a j ↔ Balanced b a) := by
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast h.lower
  have hp : (q : ℝ) + 2 ≤ p := by exact_mod_cast h.upper
  have hj' : (j : ℝ) ≤ p := by exact_mod_cast hj
  have hn : 0 < 4 * ((q : ℝ)-1) * ((p : ℝ)-q-1) :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hd : 0 < balancedH p k a j - ((p : ℝ)-2)^2 := by
    have he : 0 ≤ 4*j*((p : ℝ)-j) / (cut k a * (cut k a - 2)) :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by linarith) (by linarith))
    unfold balancedH
    linarith
  have hh := h.H_minimum hm hc
  rw [h.B_fraction, score_fraction h.size]
  constructor
  · rw [add_le_add_iff_left, div_le_div_iff_of_pos_left hn h.den_pos hd]
    unfold den
    linarith only [hh.1]
  · rw [add_right_inj, div_eq_div_iff h.den_pos.ne' hd.ne', mul_right_inj' hn.ne',
        den, sub_left_inj, eq_comm]
    exact hh.2

def candidate (p k q : ℕ) : ℝ := score p k q ((k-q)/p) ((k-q)%p)

theorem quotient_data (hq : 2 ≤ q) (hp : q + 2 ≤ p) (hqk : q ≤ k) (hk : 4 ≤ k) :
    p*((k-q)/p)+(k-q)%p+q = k ∧ (k-q)%p < p ∧ 2 < cut k ((k-q)/p) := by
  have hm : p*((k-q)/p)+(k-q)%p+q = k := by
    rw [Nat.div_add_mod, Nat.sub_add_cancel hqk]
  have h4 : 4*((k-q)/p) ≤ p*((k-q)/p) := Nat.mul_le_mul_right _ (by omega)
  have hcut : 2*((k-q)/p) + 3 < k := by omega
  have hcast : 2 * (((k-q)/p : ℕ) : ℝ) + 3 < k := by exact_mod_cast hcut
  refine ⟨hm, Nat.mod_lt _ (by omega), ?_⟩
  unfold cut
  linarith

theorem Valid.candidate_bound (h : Valid k q b) (hk : 4 ≤ k) :
    B k b q ≤ candidate p k q ∧ (B k b q = candidate p k q ↔ Balanced b ((k-q)/p)) := by
  have hqk : q ≤ k := by have := h.mass; omega
  obtain ⟨hm, hj, hc⟩ := quotient_data h.lower h.upper hqk hk
  exact h.balanced_bound hm hj.le hc

theorem balanced_witness (hq : 2 ≤ q) (hp : q + 2 ≤ p) (hqk : q ≤ k) (hk : 4 ≤ k) :
    ∃ b : Fin p → ℕ, Valid k q b ∧ Balanced b ((k-q)/p) ∧ B k b q = candidate p k q := by
  let a := (k-q)/p
  let j := (k-q)%p
  obtain ⟨hm, hj, hc⟩ := quotient_data hq hp hqk hk
  change p*a+j+q = k at hm
  change j < p at hj
  change 2 < cut k a at hc
  obtain ⟨Y, _, hY⟩ := exists_subset_card_eq (s := (univ : Finset (Fin p))) (n := j)
    (by rw [card_univ, Fintype.card_fin]; exact hj.le)
  let b : Fin p → ℕ := fun i => a + if i ∈ Y then 1 else 0
  have hb : Balanced b a := by
    intro i
    unfold b
    split <;> simp
  have hv : Valid k q b := by
    refine ⟨hq, hp, ?_, ?_⟩
    · unfold b
      rw [sum_add_distrib]
      simpa [hY] using hm
    · intro i
      unfold d
      unfold cut at hc
      rcases hb i with hi | hi <;> rw [hi] <;> push_cast <;> linarith
  exact ⟨b, hv, hb, (hv.balanced_bound hm hj.le hc).2.mpr hb⟩

theorem lower_construction (hq : 2 ≤ q) (hp : q + 2 ≤ p) (hqk : q ≤ k) (hk : 4 ≤ k) :
    ∃ (b : Fin p → ℕ) (v : Fin p → EuclideanSpace ℝ (Fin (p-1))),
      Valid k q b ∧ Balanced b ((k-q)/p) ∧ Gram k b v ∧
      (Fintype.card (Index q b) : ℝ) = ((p : ℝ)-2) * k + 2*q - p ∧
      (∀ i, ‖v i‖ = 1) ∧ (∑ a : Index q b, v a.1) = 0 ∧
      IsLeast {r : ℝ | ∃ S : Finset (Index q b), S.card = k ∧
        ‖∑ a ∈ S, v a.1‖ ^ 2 = r} (candidate p k q) := by
  obtain ⟨b, h, hb, he⟩ := balanced_witness hq hp hqk hk
  obtain ⟨v, g, hu, hz, hm⟩ := h.construction
  rw [he] at hm
  exact ⟨b, v, h, hb, g, h.length, hu, hz, hm⟩

end EuclidExact

#print axioms EuclidExact.d
#print axioms EuclidExact.D
#print axioms EuclidExact.H
#print axioms EuclidExact.den
#print axioms EuclidExact.A
#print axioms EuclidExact.x
#print axioms EuclidExact.B
#print axioms EuclidExact.copies
#print axioms EuclidExact.Valid
#print axioms EuclidExact.Valid.size
#print axioms EuclidExact.Valid.D_pos
#print axioms EuclidExact.Valid.D_eq
#print axioms EuclidExact.Valid.H_ge
#print axioms EuclidExact.Valid.den_pos
#print axioms EuclidExact.Valid.A_pos
#print axioms EuclidExact.Valid.sum_x
#print axioms EuclidExact.Valid.offset
#print axioms EuclidExact.Valid.copies_eq
#print axioms EuclidExact.Valid.capacity
#print axioms EuclidExact.Valid.theta_pos
#print axioms EuclidExact.Valid.copies_total
#print axioms EuclidExact.Valid.constant
#print axioms EuclidExact.Valid.weighted_base
#print axioms EuclidExact.Valid.theta_base
#print axioms EuclidExact.Valid.theta_moment
#print axioms EuclidExact.G
#print axioms EuclidExact.Gram
#print axioms EuclidExact.synth
#print axioms EuclidExact.gram_row
#print axioms EuclidExact.Valid.gram_theta
#print axioms EuclidExact.Gram.unit
#print axioms EuclidExact.Gram.row
#print axioms EuclidExact.Gram.centered
#print axioms EuclidExact.Gram.energy_zero
#print axioms EuclidExact.Gram.shift
#print axioms EuclidExact.Gram.energy
#print axioms EuclidExact.Gram.kernel
#print axioms EuclidExact.Valid.expand
#print axioms EuclidExact.Gram.weighted
#print axioms EuclidExact.int_gap
#print axioms EuclidExact.Gram.integer_exact
#print axioms EuclidExact.Gram.integer_minimum
#print axioms EuclidExact.Valid.realization
#print axioms EuclidExact.counts
#print axioms EuclidExact.counts_total
#print axioms EuclidExact.counts_sum
#print axioms EuclidExact.Gram.count_minimum
#print axioms EuclidExact.Gram.selection
#print axioms EuclidExact.Index
#print axioms EuclidExact.Valid.length
#print axioms EuclidExact.Gram.zero_sum
#print axioms EuclidExact.feasible
#print axioms EuclidExact.Valid.binary_selection
#print axioms EuclidExact.Gram.attained
#print axioms EuclidExact.Valid.construction
#print axioms EuclidExact.Balanced
#print axioms EuclidExact.cut
#print axioms EuclidExact.R
#print axioms EuclidExact.score
#print axioms EuclidExact.balancedH
#print axioms EuclidExact.remainderTerm
#print axioms EuclidExact.Valid.remainder_spec
#print axioms EuclidExact.Valid.H_split
#print axioms EuclidExact.Valid.H_minimum
#print axioms EuclidExact.Valid.B_fraction
#print axioms EuclidExact.score_fraction
#print axioms EuclidExact.Valid.balanced_bound
#print axioms EuclidExact.candidate
#print axioms EuclidExact.quotient_data
#print axioms EuclidExact.Valid.candidate_bound
#print axioms EuclidExact.balanced_witness
#print axioms EuclidExact.lower_construction
