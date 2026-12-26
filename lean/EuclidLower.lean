import EuclidEqualizer
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Matrix rank and the finite, unconditional lower bound for the supremum. -/

open Finset
open scoped RealInnerProductSpace

noncomputable section
namespace EuclidExact

variable {p k q : ℕ} {b : Fin p → ℕ}

def gramMatrix (k : ℕ) (b : Fin p → ℕ) : Matrix (Fin p) (Fin p) ℝ := Matrix.of (G k b)

theorem Valid.matrix_kernel (h : Valid k q b) :
    LinearMap.ker (gramMatrix k b).mulVecLin = Submodule.span ℝ {x k b 1} := by
  obtain ⟨v, g⟩ := h.realization
  apply le_antisymm
  · intro t ht
    rw [LinearMap.mem_ker] at ht
    have hz : synth v t = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      change ⟪∑ i, t i • v i, synth v t⟫ = 0
      rw [sum_inner]
      refine sum_eq_zero fun i _ => ?_
      have hi : (∑ j, G k b i j * t j) = 0 := congrFun ht i
      rw [real_inner_smul_left, g.row, hi, mul_zero]
    exact Submodule.mem_span_singleton.mpr
      ⟨∑ i, t i, funext fun i => ((g.kernel h t).mp hz i).symm⟩
  · apply Submodule.span_le.mpr
    intro t ht
    have he : t = x k b 1 := ht
    subst t
    apply LinearMap.mem_ker.mpr
    funext i
    exact h.gram_theta i

theorem Valid.matrix_spec (h : Valid k q b) :
    (gramMatrix k b).PosSemidef ∧ (gramMatrix k b).rank = p - 1 := by
  obtain ⟨v, g⟩ := h.realization
  constructor
  · have he : gramMatrix k b = Matrix.gram ℝ v := Matrix.ext fun i j => (g i j).symm
    rw [he]
    exact Matrix.posSemidef_gram ℝ v
  · have hn : x k b 1 ≠ 0 := by
      intro hzero
      have hs := h.sum_x 1
      rw [hzero] at hs
      simp at hs
    have hr := (gramMatrix k b).mulVecLin.finrank_range_add_finrank_ker
    rw [h.matrix_kernel, finrank_span_singleton hn, Module.finrank_pi, Fintype.card_fin] at hr
    unfold Matrix.rank
    omega

theorem Valid.strict_decrease {b' : Fin p → ℕ} (h : Valid k q b) (h' : Valid k q b')
    (hh : H k b < H k b') : B k b' q < B k b q := by
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast h.lower
  have hp : (q : ℝ) + 2 ≤ p := by exact_mod_cast h.upper
  have hn : 0 < 4 * ((q : ℝ)-1) * ((p : ℝ)-q-1) :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  rw [h'.B_fraction, h.B_fraction, add_lt_add_iff_left,
    div_lt_div_iff_of_pos_left hn h'.den_pos h.den_pos]
  unfold den
  linarith only [hh]

/-- Squared minima of indexed zero-sum families in the closed unit ball of dimension p-1. -/
def values (p k : ℕ) : Set ℝ :=
  {r | ∃ (m : ℕ) (_ : k ≤ m) (v : Fin m → EuclideanSpace ℝ (Fin (p-1))),
    (∀ i, ‖v i‖ ≤ 1) ∧ (∑ i, v i) = 0 ∧
    IsLeast {s : ℝ | ∃ S : Finset (Fin m), S.card = k ∧ ‖∑ i ∈ S, v i‖ ^ 2 = s} r}

def T_sq (p k : ℕ) : ℝ := sSup (values p k)

theorem values_bdd (p k : ℕ) : BddAbove (values p k) := by
  refine ⟨(k : ℝ)^2, ?_⟩
  rintro r ⟨m, _, v, hu, _, hm⟩
  obtain ⟨S, hS, rfl⟩ := hm.1
  have hb : ‖∑ i ∈ S, v i‖ ≤ (k : ℝ) := calc
    _ ≤ ∑ i ∈ S, ‖v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ S, (1 : ℝ) := sum_le_sum fun i _ => hu i
    _ = (k : ℝ) := by simp [hS]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

/-- Reindex the distinct copies by an ordinary interval of integers. -/
theorem Valid.mem_values (h : Valid k q b) : B k b q ∈ values p k := by
  obtain ⟨v, g, hu, hz, hm⟩ := h.construction
  obtain ⟨S, hS, hs⟩ := hm.1
  let m := Fintype.card (Index q b)
  let e := Fintype.equivFin (Index q b)
  let w : Fin m → EuclideanSpace ℝ (Fin (p-1)) := fun i => v (e.symm i).1
  have hk : k ≤ m := by
    rw [← hS]
    exact card_le_univ S
  refine ⟨m, hk, w, fun i => (hu _).le, ?_, ?_, ?_⟩
  · exact (Equiv.sum_comp e.symm (fun a : Index q b => v a.1)).trans hz
  · refine ⟨S.map e.toEmbedding, (card_map _).trans hS, ?_⟩
    simpa [w] using hs
  · rintro _ ⟨U, hU, rfl⟩
    exact (g.selection h (fun i => (e.symm i).1) U hU).1

theorem candidate_mem (hq : 2 ≤ q) (hp : q + 2 ≤ p) (hqk : q ≤ k) (hk : 4 ≤ k) :
    candidate p k q ∈ values p k := by
  obtain ⟨b, h, _, he⟩ := balanced_witness hq hp hqk hk
  rw [← he]
  exact h.mem_values

def centralTerm (p k q : ℕ) : ℝ :=
  1 + (R p (p/2) - 1) /
    (1 + R p ((k-q)%p) / (cut k ((k-q)/p) * (cut k ((k-q)/p) - 2)))

def centralBound (p k : ℕ) : ℝ :=
  max (centralTerm p k (p/2)) (centralTerm p k (p-p/2))

theorem R_complement (p : ℕ) : R p (p-p/2) = R p (p/2) := by
  unfold R
  rw [Nat.cast_sub (show p/2 ≤ p by omega)]
  ring

/-- The larger central term is itself a squared minimum, hence bounds the supremum below. -/
theorem central_lower (hp : 4 ≤ p) (hk : 4 ≤ k) (hqk : p-p/2 ≤ k) :
    centralBound p k ∈ values p k ∧ centralBound p k ≤ T_sq p k := by
  have hr : centralTerm p k (p/2) ∈ values p k :=
    candidate_mem (p := p) (q := p/2) (by omega) (by omega) (by omega) hk
  have hs := candidate_mem (q := p-p/2) (p := p) (by omega) (by omega) hqk hk
  unfold candidate score at hs
  rw [R_complement] at hs
  have hmem : centralBound p k ∈ values p k := by
    unfold centralBound
    rcases le_total (centralTerm p k (p/2)) (centralTerm p k (p-p/2)) with h | h
    · rw [max_eq_right h]
      exact hs
    · rw [max_eq_left h]
      exact hr
  exact ⟨hmem, le_csSup (values_bdd p k) hmem⟩

end EuclidExact

#print axioms EuclidExact.gramMatrix
#print axioms EuclidExact.Valid.matrix_kernel
#print axioms EuclidExact.Valid.matrix_spec
#print axioms EuclidExact.Valid.strict_decrease
#print axioms EuclidExact.values
#print axioms EuclidExact.T_sq
#print axioms EuclidExact.values_bdd
#print axioms EuclidExact.Valid.mem_values
#print axioms EuclidExact.candidate_mem
#print axioms EuclidExact.centralTerm
#print axioms EuclidExact.centralBound
#print axioms EuclidExact.R_complement
#print axioms EuclidExact.central_lower
