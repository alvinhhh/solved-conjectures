import SignatureCounts
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace LifeSignature

def HasSupport (p : ℕ → ℝ) (a b : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 6 → (0 < p i ↔ a ≤ i ∧ i ≤ b)

def tail (p : ℕ → ℝ) (i : ℕ) : ℝ := ∑ k ∈ Finset.Icc i 6, p k

def initial (p : ℕ → ℝ) (i : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 i, p k

def forwardRatio (p : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((7 - i : ℕ) : ℝ) * p i / tail p i

def reverseRatio (p : ℕ → ℝ) (i : ℕ) : ℝ :=
  (i : ℝ) * p i / initial p i

private theorem probabilities {w : System} {p : ℕ → ℝ} {a b c d e f : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ 6 → p i = (mass w i : ℝ) / 720)
    (data : masses w = [a, b, c, d, e, f]) :
    p 1 = (a : ℝ) / 720 ∧ p 2 = (b : ℝ) / 720 ∧ p 3 = (c : ℝ) / 720 ∧
    p 4 = (d : ℝ) / 720 ∧ p 5 = (e : ℝ) / 720 ∧ p 6 = (f : ℝ) / 720 := by
  simp only [masses, List.map_cons, List.map_nil, List.cons.injEq, and_true] at data
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := data
  rw [h 1 (by decide) (by decide), h 2 (by decide) (by decide),
      h 3 (by decide) (by decide), h 4 (by decide) (by decide),
      h 5 (by decide) (by decide), h 6 (by decide) (by decide),
      e1, e2, e3, e4, e5, e6]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem prefix_violation (p : ℕ → ℝ)
    (h : ∀ i, 1 ≤ i → i ≤ 6 → p i = (mass prefixSys i : ℝ) / 720) :
    HasSupport p 1 3 ∧ 0 < tail p 2 ∧ 0 < tail p 3 ∧
      forwardRatio p 3 < forwardRatio p 2 := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := probabilities h prefix_data.2.2
  constructor
  · intro i hi hj
    interval_cases i <;> norm_num [p1, p2, p3, p4, p5, p6]
  · have s2 : Finset.Icc 2 6 = ({2, 3, 4, 5, 6} : Finset ℕ) := by decide
    have s3 : Finset.Icc 3 6 = ({3, 4, 5, 6} : Finset ℕ) := by decide
    norm_num [forwardRatio, tail, s2, s3, Finset.sum_insert, p2, p3, p4, p5, p6]

theorem suffix_violation (p : ℕ → ℝ)
    (h : ∀ i, 1 ≤ i → i ≤ 6 → p i = (mass (dual prefixSys) i : ℝ) / 720) :
    HasSupport p 4 6 ∧ 0 < initial p 4 ∧ 0 < initial p 5 ∧
      reverseRatio p 4 < reverseRatio p 5 := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := probabilities h suffix_data.2.2
  constructor
  · intro i hi hj
    interval_cases i <;> norm_num [p1, p2, p3, p4, p5, p6]
  · have s4 : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
    have s5 : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
    norm_num [reverseRatio, initial, s4, s5, Finset.sum_insert, p1, p2, p3, p4, p5]

theorem middle_support (p : ℕ → ℝ)
    (h : ∀ i, 1 ≤ i → i ≤ 6 → p i = (mass middleSys i : ℝ) / 720) :
    HasSupport p 3 4 := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := probabilities h middle_data.2.2
  intro i hi hj
  interval_cases i <;> norm_num [p1, p2, p3, p4, p5, p6]

end LifeSignature
end
