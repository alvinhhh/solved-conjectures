import StreamGrid
import StreamMarkers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The rational grid has a common strict rounding margin. -/
noncomputable section
namespace BinomialRows.Stream
open Finset

variable {α : Type*} [LinearOrder α] {d n P : ℕ}

theorem span_pow (z : α) (k : ℕ) : Span k (fun u => (u.count z : ℝ)^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact Span.const 1
  | succ k ih => simp only [pow_succ]; exact ih.times z

theorem span_finite {I : Type*} (s : Finset I) (f : I → List α → ℝ)
    (hf : ∀ i, Span d (f i)) : Span d (fun u => ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Span.const 0
  | @insert a s ha ih => simp only [sum_insert ha]; exact (hf a).add ih

def rate (n : ℕ) (c : Column d P) (i : ℕ) : ℝ := (raw n c i : ℝ) / P
def errorAt (n : ℕ) (c : Column d P) (i : ℕ) : ℝ := rate n c i - rankAt n c i
def aim (n : ℕ) (c : Column d P) (i : ℕ) : ℝ := rate n c i + 1 / (2 * P : ℝ)

theorem span_aim (z : α) (n : ℕ) (c : Column d P) (hd : 1 ≤ d) :
    Span d (fun u => aim n c (u.count z)) := by
  simp only [aim,rate,raw,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_pow,div_eq_inv_mul]
  refine Span.add (Span.smul _ (Span.add (Span.smul _ ((letter z).mono hd)) ?_))
    (Span.const _)
  exact span_finite _ (fun j : Fin (d+1) => fun u => (coeff n c j : ℝ) * (u.count z : ℝ)^j.val)
    (fun j => ((span_pow z j.val).mono (Nat.le_of_lt_succ j.isLt)).smul _)

variable [NeZero P]

theorem error_eq (n : ℕ) (c : Column d P) (i : ℕ) :
    errorAt n c i = ((raw n c i % P : ℕ) : ℝ) / P := by
  have hp : (0 : ℝ) < P := by exact_mod_cast NeZero.pos P
  have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div (raw n c i) P)
  rw [Nat.cast_add,Nat.cast_mul] at e
  unfold errorAt rate rankAt
  field_simp
  linarith

theorem rate_ge (n : ℕ) (c : Column d P) (i : ℕ) : (i : ℝ) ≤ rate n c i := by
  have hp : (0 : ℝ) < P := by exact_mod_cast NeZero.pos P
  apply (le_div_iff₀ hp).mpr
  exact_mod_cast (show i*P ≤ raw n c i by rw [mul_comm,raw]; omega)

theorem rate_zero (n : ℕ) (c : Column d P) : rate n c 0 < 1 := by
  have hp : (0 : ℝ) < P := by exact_mod_cast NeZero.pos P
  rw [rate,raw_zero,div_lt_one hp]
  exact_mod_cast (c 0).val_lt

theorem error_bounds (n : ℕ) (c : Column d P) (i : ℕ) :
    0 ≤ errorAt n c i ∧ errorAt n c i < 1 := by
  have hp : (0 : ℝ) < P := by exact_mod_cast NeZero.pos P
  rw [error_eq, div_lt_one hp]
  exact ⟨by positivity,by exact_mod_cast Nat.mod_lt _ (NeZero.pos P)⟩

theorem aim_bounds (n : ℕ) (c : Column d P) (i : ℕ) :
    (rankAt n c i : ℝ) < aim n c i ∧ aim n c i < (rankAt n c i : ℝ) + 1 := by
  have hp : (0 : ℝ) < P := by exact_mod_cast NeZero.pos P
  have e := error_eq n c i
  have hb : ((raw n c i % P : ℕ) : ℝ) + 1 ≤ P := by
    exact_mod_cast (Nat.mod_lt (raw n c i) (NeZero.pos P))
  have hh : errorAt n c i + 1/(2 * P : ℝ) < 1 := by
    rw [e]
    field_simp
    linarith
  have h := (error_bounds n c i).1
  have hpos : (0:ℝ) < 1/(2*P : ℝ) := by positivity
  unfold errorAt at h hh
  unfold aim
  constructor <;> linarith

abbrev Grid (z : α) (d P : ℕ) := Other z → Column d P

def ranks {z : α} (n : ℕ) (c : Grid z d P) := fun j => rankAt n (c j)

theorem grid_words [Fintype α] {z : α} (n : ℕ) (hd : 1 ≤ d) (c : Grid z d P) :
    ∃ w, StreamWord z n d (ranks n c) w :=
  make_stream z n d (ranks n c) (fun j => aim n (c j)) hd
    (fun j => span_aim z n (c j) hd) (fun j i => (aim_bounds n (c j) i).1)
    (fun j i => (aim_bounds n (c j) i).2) (fun j => rank_zero n (c j))
    (fun j => ranks_mono n (c j)) (fun j => rank_slope (c j) hd)

end BinomialRows.Stream

#print axioms BinomialRows.Stream.span_pow
#print axioms BinomialRows.Stream.span_finite
#print axioms BinomialRows.Stream.rate
#print axioms BinomialRows.Stream.errorAt
#print axioms BinomialRows.Stream.aim
#print axioms BinomialRows.Stream.span_aim
#print axioms BinomialRows.Stream.error_eq
#print axioms BinomialRows.Stream.rate_ge
#print axioms BinomialRows.Stream.rate_zero
#print axioms BinomialRows.Stream.error_bounds
#print axioms BinomialRows.Stream.aim_bounds
#print axioms BinomialRows.Stream.Grid
#print axioms BinomialRows.Stream.ranks
#print axioms BinomialRows.Stream.grid_words
