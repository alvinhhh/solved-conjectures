import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! Orthogonality of individual vertex signs under the uniform finite sum. -/

noncomputable section
open Finset

namespace ThreeColor

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> simp [sign]

theorem sign_mul_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> simp [sign]

variable {V : Type*} [DecidableEq V]

def flipAt (u : V) (s : V → Bool) (v : V) : Bool :=
  if v = u then !(s v) else s v

theorem flipAt_involutive (u : V) : Function.Involutive (flipAt u) := by
  intro s
  funext v
  by_cases h : v = u <;> simp [flipAt, h]

variable [Fintype V]

theorem mixed_sign_sum {u v : V} (h : v ≠ u) :
    (∑ s : V → Bool, sign (s u) * sign (s v)) = 0 := by
  have he := (flipAt_involutive u).bijective.sum_comp
    (fun s : V → Bool => sign (s u) * sign (s v))
  simp only [flipAt, ite_true, ite_eq_right h, sign_not, neg_mul, sum_neg_distrib] at he
  linarith

theorem weighted_sign_sum (a b : ℝ) {u v : V} (h : v ≠ u) :
    (∑ s : V → Bool, (a * sign (s u)) * (b * sign (s v))) = 0 := by
  calc
    _ = ∑ s : V → Bool, a * b * (sign (s u) * sign (s v)) := by
      apply sum_congr rfl
      intro s _
      ring
    _ = 0 := by rw [← mul_sum, mixed_sign_sum h, mul_zero]

/-- Only the diagonal survives, even when the sampled vertices form a proper subset. -/
theorem sign_square_sum {I : Type*} [Fintype I] (v : I → V)
    (hv : Function.Injective v) (a : I → ℝ) :
    (∑ s : V → Bool, (∑ i, a i * sign (s (v i))) ^ 2) =
      (Fintype.card (V → Bool) : ℝ) * ∑ i, (a i) ^ 2 := by
  simp only [sq, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm, sum_eq_single_of_mem i (mem_univ i)]
  · simp only [mul_mul_mul_comm (a i) _ (a i), sign_mul_self, mul_one,
      sum_const, card_univ, nsmul_eq_mul]
  · intro j _ hji
    exact weighted_sign_sum _ _ (hv.ne hji)

end ThreeColor

/-! Three choices of middle color, with one sign per vertex. Only signs on the
middle class are used. The high class contributes a telescoping potential. -/

namespace ThreeColor

abbrev Color := Fin 3

def low (k : Color) : Color := finRotate 3 k

def level (k a : Color) (x : Bool) : ℕ :=
  if a = k then (if x then 2 else 0) else if a = low k then 1 else 3

def high (k a : Color) : ℤ := if a = k ∨ a = low k then 0 else 1

def incident (k a b : Color) : ℤ := if a = low k ∧ b = k then 1 else 0

def coefficient (k a b c : Color) : ℤ := incident k a b - incident k c b

theorem levels_ne : ∀ (k a b : Color) (x y : Bool), a ≠ b → level k a x ≠ level k b y := by
  decide

/-- On proper edges, the only comparisons depending on a sign join low and middle. -/
theorem edge_table : ∀ (k a b : Color) (x y : Bool), a ≠ b →
    (if level k a x < level k b y then (1 : ℤ) else -1) =
      high k b - high k a +
      (incident k a b * (if y then 1 else -1) - incident k b a * (if x then 1 else -1)) := by
  decide

theorem coefficient_table : ∀ a b c : Color, a ≠ b → b ≠ c →
    coefficient 0 a b c ^ 2 + coefficient 1 a b c ^ 2 + coefficient 2 a b c ^ 2 =
      if a = c then 0 else 1 := by
  decide

theorem coefficient_squares (a b c : Color) (hab : a ≠ b) (hbc : b ≠ c) :
    (∑ k : Color, (coefficient k a b c : ℝ) ^ 2) = if a = c then 0 else 1 := by
  rw [Fin.sum_univ_three]
  have h := congrArg (fun z : ℤ => (z : ℝ)) (coefficient_table a b c hab hbc)
  simpa only [Int.cast_add, Int.cast_pow, apply_ite (fun z : ℤ => (z : ℝ)),
    Int.cast_zero, Int.cast_one] using h

variable {V : Type*}

/-- Signed comparison in a genuine linear order. -/
def arc (L : LinearOrder V) (u v : V) : ℝ :=
  letI := L
  if u < v then 1 else -1

def circulation {m : ℕ} (L : LinearOrder V) (v : Fin m → V) : ℝ :=
  ∑ i, arc L (v i) (v (finRotate m i))

def Proper {m : ℕ} (w : Fin m → Color) : Prop :=
  ∀ i, w i ≠ w (finRotate m i)

def localCoeff {m : ℕ} (w : Fin m → Color) (k : Color) (i : Fin m) : ℝ :=
  coefficient k (w ((finRotate m).symm i)) (w i) (w (finRotate m i))

variable [Fintype V]

def key (c : V → Color) (k : Color) (s : V → Bool) (u : V) :
    ℕ ×ₗ Fin (Fintype.card V) :=
  toLex (level k (c u) (s u), Fintype.equivFin V u)

theorem key_injective (c : V → Color) (k : Color) (s : V → Bool) :
    Function.Injective (key c k s) := by
  intro u v h
  exact (Fintype.equivFin V).injective (congrArg (fun z => (ofLex z).2) h)

@[instance_reducible] def signedOrder (c : V → Color) (k : Color) (s : V → Bool) : LinearOrder V :=
  LinearOrder.lift' (key c k s) (key_injective c k s)

theorem arc_signedOrder (c : V → Color) (k : Color) (s : V → Bool) (u v : V)
    (h : c u ≠ c v) :
    arc (signedOrder c k s) u v =
      (high k (c v) : ℝ) - high k (c u) +
        ((incident k (c u) (c v) : ℝ) * sign (s v) -
         (incident k (c v) (c u) : ℝ) * sign (s u)) := by
  change (if key c k s u < key c k s v then (1 : ℝ) else -1) = _
  have he : key c k s u < key c k s v ↔ level k (c u) (s u) < level k (c v) (s v) := by
    unfold key
    rw [Prod.Lex.toLex_lt_toLex]
    simp only [levels_ne k (c u) (c v) (s u) (s v) h, false_and, or_false]
  rw [if_congr he rfl rfl]
  have ht := congrArg (fun z : ℤ => (z : ℝ)) (edge_table k (c u) (c v) (s u) (s v) h)
  simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, apply_ite (fun z : ℤ => (z : ℝ)),
    Int.cast_one, Int.cast_neg, sign] using ht

end ThreeColor

namespace ThreeColor

variable {m : ℕ} {V : Type*}

/-- Move the incoming term back to its vertex and cancel the potential. -/
theorem regroup (p e : Fin m → ℝ) (f : Fin m → Fin m → ℝ) :
    (∑ i, (p (finRotate m i) - p i +
      (f i (finRotate m i) * e (finRotate m i) - f (finRotate m i) i * e i))) =
    ∑ i, (f ((finRotate m).symm i) i - f (finRotate m i) i) * e i := by
  have hr := Equiv.sum_comp (finRotate m) (fun i => f ((finRotate m).symm i) i * e i)
  simp only [Equiv.symm_apply_apply] at hr
  simp only [sum_add_distrib, sum_sub_distrib, Equiv.sum_comp (finRotate m) p,
    sub_self, zero_add, sub_mul, hr]

theorem circulation_formula [Fintype V] (v : Fin m → V) (c : V → Color)
    (hc : Proper (c ∘ v)) (k : Color) (s : V → Bool) :
    circulation (signedOrder c k s) v =
      ∑ i, localCoeff (c ∘ v) k i * sign (s (v i)) := by
  unfold circulation
  have ha := fun i => arc_signedOrder c k s (v i) (v (finRotate m i)) (hc i)
  simp only [ha, localCoeff, coefficient, Function.comp_apply, Int.cast_sub]
  exact regroup (fun i => high k (c (v i))) (fun i => sign (s (v i)))
    (fun i j => incident k (c (v i)) (c (v j)))

/-- Number of vertices whose two neighbors have distinct colors. -/
def turns (w : Fin m → Color) : ℝ :=
  ∑ i, if w ((finRotate m).symm i) = w (finRotate m i) then 0 else 1

theorem sum_localCoeff (w : Fin m → Color) (hw : Proper w) :
    (∑ k : Color, ∑ i, localCoeff w k i ^ 2) = turns w := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have hp := hw ((finRotate m).symm i)
  rw [Equiv.apply_symm_apply] at hp
  exact coefficient_squares _ _ _ hp (hw i)

/-- The same order samples work on every simple cycle of the colored graph. -/
theorem circulation_square_sum [Fintype V] [DecidableEq V] (v : Fin m → V)
    (hv : Function.Injective v) (c : V → Color) (hc : Proper (c ∘ v)) :
    (∑ k : Color, ∑ s : V → Bool, circulation (signedOrder c k s) v ^ 2) =
      (Fintype.card (V → Bool) : ℝ) * turns (c ∘ v) := by
  simp only [circulation_formula v c hc, sign_square_sum v hv, ← mul_sum,
    sum_localCoeff _ hc]

end ThreeColor

namespace ThreeColor

theorem turns_le {m : ℕ} (w : Fin m → Color) : turns w ≤ m := by
  calc
    _ ≤ ∑ _i : Fin m, (1 : ℝ) := by
      apply sum_le_sum
      intro i _
      split <;> norm_num
    _ = _ := by simp

theorem opposite_equal : ∀ a b c d : Color,
    a ≠ b → b ≠ c → c ≠ d → d ≠ a → a = c ∨ b = d := by
  decide

theorem turns_four (w : Fin 4 → Color) (hw : Proper w) : turns w ≤ 2 := by
  have ho := opposite_equal (w 0) (w 1) (w 2) (w 3) (hw 0) (hw 1) (hw 2) (hw 3)
  unfold turns
  rw [Fin.sum_univ_four]
  change (if w 3 = w 1 then (0 : ℝ) else 1) + (if w 0 = w 2 then 0 else 1) +
    (if w 1 = w 3 then 0 else 1) + (if w 2 = w 0 then 0 else 1) ≤ 2
  rcases ho with h | h <;> rw [ite_eq_left h, ite_eq_left h.symm] <;> split_ifs <;> norm_num

def parity (m : ℕ) : ℝ := (m % 2 : ℕ)

/-- The four-cycle estimate is the only place the trivial count is insufficient. -/
theorem scalar_cycle {m : ℕ} (hm : 3 ≤ m) (w : Fin m → Color) (hw : Proper w) :
    6 * turns w ≤ (m : ℝ) ^ 2 + 9 * parity m := by
  have ht := turns_le w
  by_cases h : 6 ≤ m
  · have h' : (6 : ℝ) ≤ m := by exact_mod_cast h
    have hp : 0 ≤ parity m := Nat.cast_nonneg _
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr h')]
  have hc : m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hc with rfl | rfl | rfl
  · norm_num [parity] at ht ⊢
    linarith
  · have ht' := turns_four w hw
    norm_num [parity]
    linarith
  · norm_num [parity] at ht ⊢
    linarith

end ThreeColor

/-! Finite nonnegative weighted families of simple cycles. An index can encode
a supported permutation together with one occurrence of a long cycle. -/

namespace ThreeColor

structure Cycle (V : Type*) where
  len : ℕ
  long : 3 ≤ len
  vertex : Fin len → V
  simple : Function.Injective vertex

variable {I V : Type*} [Fintype I]

def cost (C : I → Cycle V) (w : I → ℝ) (L : LinearOrder V) : ℝ :=
  ∑ i, w i * circulation L (C i).vertex ^ 2

def B (C : I → Cycle V) (w : I → ℝ) : ℝ :=
  ∑ i, w i * ((C i).len : ℝ) ^ 2

def O (C : I → Cycle V) (w : I → ℝ) : ℝ :=
  ∑ i, w i * parity (C i).len

def T (C : I → Cycle V) (w : I → ℝ) (c : V → Color) : ℝ :=
  ∑ i, w i * turns (c ∘ (C i).vertex)

theorem weighted_cycle_bound (C : I → Cycle V) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (c : V → Color) (hc : ∀ i, Proper (c ∘ (C i).vertex)) :
    6 * T C w c ≤ B C w + 9 * O C w := by
  unfold T B O
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (scalar_cycle (C i).long _ (hc i)) (hw i)
  linarith only [h]

variable [Fintype V]

/-- Sum over the very same linear orders for the whole family. -/
theorem cost_sum [DecidableEq V] (C : I → Cycle V) (w : I → ℝ)
    (c : V → Color) (hc : ∀ i, Proper (c ∘ (C i).vertex)) :
    (∑ k : Color, ∑ s : V → Bool, cost C w (signedOrder c k s)) =
      (Fintype.card (V → Bool) : ℝ) * T C w c := by
  calc
    _ = ∑ k : Color, ∑ i, ∑ s : V → Bool,
        w i * circulation (signedOrder c k s) (C i).vertex ^ 2 := by
      apply sum_congr rfl
      intro k _
      unfold cost
      rw [sum_comm]
    _ = ∑ i, w i * (∑ k : Color, ∑ s : V → Bool,
        circulation (signedOrder c k s) (C i).vertex ^ 2) := by
      rw [sum_comm]
      simp only [mul_sum]
    _ = _ := by
      unfold T
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [circulation_square_sum _ (C i).simple c (hc i)]
      ring

def orderTable (L : LinearOrder V) : V → V → Bool :=
  letI := L
  fun u v => decide (u < v)

omit [Fintype V] in
theorem orderTable_injective : Function.Injective (orderTable (V := V)) := by
  intro L M h
  apply LinearOrder.ext_lt
  intro u v
  exact decide_eq_decide.mp (congrFun (congrFun h u) v)

theorem exists_min_cost (C : I → Cycle V) (w : I → ℝ) :
    ∃ L : LinearOrder V, ∀ M, cost C w L ≤ cost C w M := by
  classical
  let _ : Fintype (LinearOrder V) := Fintype.ofInjective orderTable orderTable_injective
  let _ : Nonempty (LinearOrder V) := ⟨signedOrder (fun _ => 0) 0 (fun _ => true)⟩
  exact Finite.exists_min (cost C w)

def q (C : I → Cycle V) (w : I → ℝ) : ℝ :=
  cost C w (exists_min_cost C w).choose

theorem q_le_cost (C : I → Cycle V) (w : I → ℝ) (L : LinearOrder V) :
    q C w ≤ cost C w L :=
  (exists_min_cost C w).choose_spec L

theorem q_le_turns (C : I → Cycle V) (w : I → ℝ)
    (c : V → Color) (hc : ∀ i, Proper (c ∘ (C i).vertex)) :
    3 * q C w ≤ T C w c := by
  classical
  have h : (∑ _k : Color, ∑ _s : V → Bool, q C w) ≤
      ∑ k : Color, ∑ s : V → Bool, cost C w (signedOrder c k s) := by
    apply sum_le_sum
    intro k _
    apply sum_le_sum
    intro s _
    exact q_le_cost C w _
  rw [cost_sum C w c hc] at h
  simp only [sum_const, card_univ, nsmul_eq_mul, Color, Fintype.card_fin] at h
  have hn : (0 : ℝ) < Fintype.card (V → Bool) := by
    exact_mod_cast (Fintype.card_pos (α := V → Bool))
  rw [Nat.cast_ofNat, mul_left_comm] at h
  exact le_of_mul_le_mul_left h hn

theorem scalar_bound (C : I → Cycle V) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (c : V → Color) (hc : ∀ i, Proper (c ∘ (C i).vertex)) :
    18 * q C w ≤ B C w + 9 * O C w := by
  linarith only [q_le_turns C w c hc, weighted_cycle_bound C w hw c hc]

/-- A graph with the specified cycle edges and a proper three-coloring suffices. -/
theorem scalar_three_colorable (adj : V → V → Prop)
    (hcol : ∃ c : V → Color, ∀ u v, adj u v → c u ≠ c v)
    (C : I → Cycle V) (hedge : ∀ i j, adj ((C i).vertex j)
      ((C i).vertex (finRotate (C i).len j))) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    18 * q C w ≤ B C w + 9 * O C w := by
  obtain ⟨c, hc⟩ := hcol
  apply scalar_bound C w hw c
  intro i j
  exact hc _ _ (hedge i j)

end ThreeColor
