import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Lower bounds for the colour count

Section 5 of the proof expresses each completed phase by a balance
equation. Here we deduce the phase inequalities, sum over a list of
phases and prove the bounds for a final triple and for a singleton
opening. The balance equations, move counts and partition of the
parts into phases are hypotheses. See PoolAnswer for the remaining
numerical comparisons in Cases 2 and 3.
-/

namespace PoolPhases

/-- `h t = floor((t-1)/2)`, equal to `ceil(t/2) - 1`. -/
def h (t : ℕ) : ℤ := ((t : ℤ) - 1) / 2

theorem h_two_le (t : ℕ) : 2 * h t ≤ (t : ℤ) - 1 := by unfold h; omega

theorem h_two_ge (t : ℕ) : (t : ℤ) - 2 ≤ 2 * h t := by unfold h; omega

theorem h_parity (t : ℕ) : 2 * h t = (t : ℤ) - 2 + (t : ℤ) % 2 := by unfold h; omega

theorem h_eq_ceil (t : ℕ) : h t = ((t : ℤ) + 1) / 2 - 1 := by unfold h; omega

theorem h_three : h 3 = 1 := by unfold h; omega

theorem h_ge_one (t : ℕ) (ht : 3 ≤ t) : 1 ≤ h t := by unfold h; omega

/-- `sum_Q (s - 2)`, the right side of (4). -/
def sumSub2 (Q : List ℕ) : ℤ := (Q.map (fun s : ℕ => (s : ℤ) - 2)).sum

/-- `sum_Q (h s - 1)`; for the list of all non-singleton sizes this is `H - n`. -/
def excess (Q : List ℕ) : ℤ := (Q.map (fun s : ℕ => h s - 1)).sum

def floorHalfSum (Q : List ℕ) : ℤ := (Q.map (fun s : ℕ => (s : ℤ) / 2)).sum

def ceilHalfSum (Q : List ℕ) : ℤ := (Q.map (fun s : ℕ => ((s : ℤ) + 1) / 2)).sum

def sizeSum (Q : List ℕ) : ℤ := (Q.map (fun s : ℕ => (s : ℤ))).sum

theorem sumSub2_nil : sumSub2 [] = 0 := rfl

theorem sumSub2_cons (s : ℕ) (Q : List ℕ) : sumSub2 (s :: Q) = (s : ℤ) - 2 + sumSub2 Q := rfl

theorem excess_cons (s : ℕ) (Q : List ℕ) : excess (s :: Q) = h s - 1 + excess Q := rfl

theorem floorHalfSum_cons (s : ℕ) (Q : List ℕ) :
    floorHalfSum (s :: Q) = (s : ℤ) / 2 + floorHalfSum Q := rfl

theorem ceilHalfSum_cons (s : ℕ) (Q : List ℕ) :
    ceilHalfSum (s :: Q) = ((s : ℤ) + 1) / 2 + ceilHalfSum Q := rfl

theorem sizeSum_cons (s : ℕ) (Q : List ℕ) : sizeSum (s :: Q) = (s : ℤ) + sizeSum Q := rfl

theorem excess_append (L M : List ℕ) : excess (L ++ M) = excess L + excess M := by
  simp [excess]

theorem floorHalfSum_append (L M : List ℕ) :
    floorHalfSum (L ++ M) = floorHalfSum L + floorHalfSum M := by
  simp [floorHalfSum]

theorem excess_perm (L M : List ℕ) (hp : L.Perm M) : excess L = excess M := by
  unfold excess
  exact (hp.map (fun s : ℕ => h s - 1)).sum_eq

theorem floorHalfSum_perm (L M : List ℕ) (hp : L.Perm M) : floorHalfSum L = floorHalfSum M := by
  unfold floorHalfSum
  exact (hp.map (fun s : ℕ => (s : ℤ) / 2)).sum_eq

/-- `2 (h s - 1) <= s - 3` summed over a list. -/
theorem two_excess_add_length_le (Q : List ℕ) : 2 * excess Q + (Q.length : ℤ) ≤ sumSub2 Q := by
  induction Q with
  | nil => simp [excess, sumSub2]
  | cons s Q ih =>
    rw [excess_cons, sumSub2_cons, List.length_cons]
    have h1 := h_two_le s
    omega

/-- `s - 2 <= 2 (h s - 1) + 2` summed over a list. -/
theorem sumSub2_le (Q : List ℕ) : sumSub2 Q ≤ 2 * excess Q + 2 * (Q.length : ℤ) := by
  induction Q with
  | nil => simp [excess, sumSub2]
  | cons s Q ih =>
    rw [excess_cons, sumSub2_cons, List.length_cons]
    have h1 := h_two_ge s
    omega

theorem sumSub2_add_length_le_floor (Q : List ℕ) :
    sumSub2 Q + (Q.length : ℤ) ≤ 2 * floorHalfSum Q := by
  induction Q with
  | nil => simp [floorHalfSum, sumSub2]
  | cons s Q ih =>
    rw [floorHalfSum_cons, sumSub2_cons, List.length_cons]
    omega

/-- `sum ceil(s/2) = H + n = (H - n) + 2n`. -/
theorem ceilHalfSum_eq (Q : List ℕ) : ceilHalfSum Q = excess Q + 2 * (Q.length : ℤ) := by
  induction Q with
  | nil => simp [excess, ceilHalfSum]
  | cons s Q ih =>
    rw [excess_cons, ceilHalfSum_cons, List.length_cons]
    have h1 := h_eq_ceil s
    omega

theorem sizeSum_eq (Q : List ℕ) : sizeSum Q = floorHalfSum Q + ceilHalfSum Q := by
  induction Q with
  | nil => simp [sizeSum, floorHalfSum, ceilHalfSum]
  | cons s Q ih =>
    rw [sizeSum_cons, floorHalfSum_cons, ceilHalfSum_cons]
    omega

theorem excess_nonneg (Q : List ℕ) (hQ : ∀ s ∈ Q, 3 ≤ s) : 0 ≤ excess Q := by
  induction Q with
  | nil => simp [excess]
  | cons s Q ih =>
    rw [excess_cons]
    have h1 := h_ge_one s (hQ s (by simp))
    have h2 := ih (fun r hr => hQ r (by simp [hr]))
    omega

/-- Triples contribute nothing to `H - n`. -/
theorem excess_triples (Q : List ℕ) (hQ : ∀ s ∈ Q, s = 3) : excess Q = 0 := by
  induction Q with
  | nil => simp [excess]
  | cons s Q ih =>
    rw [excess_cons]
    have h1 : h s = 1 := by rw [hQ s (by simp)]; exact h_three
    have h2 := ih (fun r hr => hQ r (by simp [hr]))
    omega

/-- A phase `i >= 1`: Bob opens a part of size `t`; then Alice opens `x` singletons and the
non-singletons listed in `Q`, and eats `e` times. -/
structure Phase where
  t : ℕ
  x : ℕ
  e : ℕ
  Q : List ℕ

/-- Equation (4) for a phase `i >= 1`. -/
def PhaseValid (p : Phase) : Prop :=
  (p.x : ℤ) + 2 * (p.e : ℤ) = (p.t : ℤ) + sumSub2 p.Q

/-- (II) with its slack: twice the gap is at least `x + |Q| - [t odd]`. -/
theorem phase_slack (p : Phase) (hv : PhaseValid p) :
    (p.x : ℤ) + (p.Q.length : ℤ) - (p.t : ℤ) % 2
      ≤ 2 * (((p.e : ℤ) - 2) - (h p.t - 1 + excess p.Q - (p.x : ℤ))) := by
  have h1 := two_excess_add_length_le p.Q
  have h2 := h_parity p.t
  unfold PhaseValid at hv
  omega

/-- If `t` is odd and `Q` is empty then `x` is odd, in particular `x = 0` is impossible. -/
theorem phase_parity (p : Phase) (hv : PhaseValid p) (hodd : p.t % 2 = 1) (hQ : p.Q = []) :
    p.x % 2 = 1 := by
  unfold PhaseValid at hv
  rw [hQ, sumSub2_nil] at hv
  omega

/-- The slack in (II) is nonnegative (the case `x = 0`, `Q` empty, `t` odd is excluded by parity). -/
theorem phase_slack_nonneg (p : Phase) (hv : PhaseValid p) :
    0 ≤ (p.x : ℤ) + (p.Q.length : ℤ) - (p.t : ℤ) % 2 := by
  have h1 := two_excess_add_length_le p.Q
  have h2 := sumSub2_le p.Q
  unfold PhaseValid at hv
  omega

/-- (II) for a phase `i >= 1`: `e - 2 >= h t - 1 + sum_Q (h s - 1) - x`. -/
theorem phase_ineq (p : Phase) (hv : PhaseValid p) :
    h p.t - 1 + excess p.Q - (p.x : ℤ) ≤ (p.e : ℤ) - 2 := by
  have h1 := phase_slack p hv
  have h2 := phase_slack_nonneg p hv
  omega

/-- (II) for phase 0 with its slack: twice the gap is at least `x0 + |Q0| - 1`. -/
theorem phase0_slack (x0 e0 : ℕ) (Q0 : List ℕ)
    (h0 : (x0 : ℤ) + 2 * (e0 : ℤ) = 1 + sumSub2 Q0) :
    (x0 : ℤ) + (Q0.length : ℤ) - 1 ≤ 2 * ((e0 : ℤ) - (1 + excess Q0 - (x0 : ℤ))) := by
  have h1 := two_excess_add_length_le Q0
  omega

/-- Alice opens something in phase 0. -/
theorem phase0_slack_nonneg (x0 e0 : ℕ) (Q0 : List ℕ)
    (h0 : (x0 : ℤ) + 2 * (e0 : ℤ) = 1 + sumSub2 Q0) :
    0 ≤ (x0 : ℤ) + (Q0.length : ℤ) - 1 := by
  have h1 := two_excess_add_length_le Q0
  have h2 := sumSub2_le Q0
  omega

/-- (II) for phase 0: `e0 >= 1 + sum_Q0 (h s - 1) - x0`. -/
theorem phase0_ineq (x0 e0 : ℕ) (Q0 : List ℕ)
    (h0 : (x0 : ℤ) + 2 * (e0 : ℤ) = 1 + sumSub2 Q0) :
    1 + excess Q0 - (x0 : ℤ) ≤ (e0 : ℤ) := by
  have h1 := phase0_slack x0 e0 Q0 h0
  have h2 := phase0_slack_nonneg x0 e0 Q0 h0
  omega

/-- If Alice opens no non-singleton in phase 0 then it is a single singleton and no eat. -/
theorem phase0_empty (x0 e0 : ℕ) (h0 : (x0 : ℤ) + 2 * (e0 : ℤ) = 1 + sumSub2 []) :
    x0 = 1 ∧ e0 = 0 := by
  rw [sumSub2_nil] at h0
  omega

def sumE (ps : List Phase) : ℤ := (ps.map (fun p => (p.e : ℤ))).sum

def sumX (ps : List Phase) : ℤ := (ps.map (fun p => (p.x : ℤ))).sum

def phaseExcess (ps : List Phase) : ℤ := (ps.map (fun p => h p.t - 1 + excess p.Q)).sum

/-- All non-singleton sizes opened in the given phases (Bob's and Alice's). -/
def openedSizes : List Phase → List ℕ
  | [] => []
  | p :: ps => p.t :: (p.Q ++ openedSizes ps)

theorem sumE_cons (p : Phase) (ps : List Phase) : sumE (p :: ps) = (p.e : ℤ) + sumE ps := rfl

theorem sumX_cons (p : Phase) (ps : List Phase) : sumX (p :: ps) = (p.x : ℤ) + sumX ps := rfl

theorem phaseExcess_cons (p : Phase) (ps : List Phase) :
    phaseExcess (p :: ps) = h p.t - 1 + excess p.Q + phaseExcess ps := rfl

theorem openedSizes_cons (p : Phase) (ps : List Phase) :
    openedSizes (p :: ps) = p.t :: (p.Q ++ openedSizes ps) := rfl

theorem excess_openedSizes (ps : List Phase) : excess (openedSizes ps) = phaseExcess ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [openedSizes_cons, excess_cons, excess_append, ih, phaseExcess_cons]
    omega

/-- (II) summed over phases `1..j`: `sum (e_i - 2) >= sum (h t_i - 1 + sum_{Q_i} (h s - 1)) - sum x_i`. -/
theorem phases_sum (ps : List Phase) (hv : ∀ p ∈ ps, PhaseValid p) :
    phaseExcess ps - sumX ps ≤ sumE ps - 2 * (ps.length : ℤ) := by
  induction ps with
  | nil => simp [phaseExcess, sumX, sumE]
  | cons p ps ih =>
    have h1 := phase_ineq p (hv p (by simp))
    have h2 := ih (fun q hq => hv q (by simp [hq]))
    rw [phaseExcess_cons, sumX_cons, sumE_cons, List.length_cons]
    omega

/-- (II), aggregated form `e - 2j >= 1 - A + (H - n)`: `S` lists all non-singleton sizes, `ps` the
phases `1..j`, `rest` the parts not opened before Bob's last opening (all triples). -/
theorem eats_lower (A : ℕ) (S : List ℕ) (x0 e0 : ℕ) (Q0 : List ℕ) (ps : List Phase)
    (rest : List ℕ) (e : ℤ)
    (h0 : (x0 : ℤ) + 2 * (e0 : ℤ) = 1 + sumSub2 Q0)
    (hv : ∀ p ∈ ps, PhaseValid p)
    (hperm : S.Perm (Q0 ++ openedSizes ps ++ rest))
    (hrest : ∀ s ∈ rest, s = 3)
    (hA : (x0 : ℤ) + sumX ps ≤ (A : ℤ))
    (he : (e0 : ℤ) + sumE ps ≤ e) :
    1 - (A : ℤ) + excess S ≤ e - 2 * (ps.length : ℤ) := by
  have e1 : excess S = excess Q0 + phaseExcess ps := by
    rw [excess_perm S _ hperm, excess_append, excess_append, excess_openedSizes,
      excess_triples rest hrest]
    omega
  have e2 := phases_sum ps hv
  have e3 := phase0_ineq x0 e0 Q0 h0
  omega

/-- (II), global estimate: with the move count (3), `chi >= 2K - 2b - 1 + e`, where `K = A + n`
and `b = j + 1`, one gets `chi >= A + sum ceil(s/2) - 2 = P - 2`. -/
theorem global_P_minus_two (A : ℕ) (S : List ℕ) (x0 e0 : ℕ) (Q0 : List ℕ) (ps : List Phase)
    (rest : List ℕ) (e chi : ℤ)
    (h0 : (x0 : ℤ) + 2 * (e0 : ℤ) = 1 + sumSub2 Q0)
    (hv : ∀ p ∈ ps, PhaseValid p)
    (hperm : S.Perm (Q0 ++ openedSizes ps ++ rest))
    (hrest : ∀ s ∈ rest, s = 3)
    (hA : (x0 : ℤ) + sumX ps ≤ (A : ℤ))
    (he : (e0 : ℤ) + sumE ps ≤ e)
    (hchi : 2 * ((A : ℤ) + (S.length : ℤ)) - 2 * ((ps.length : ℤ) + 1) - 1 + e ≤ chi) :
    (A : ℤ) + ceilHalfSum S - 2 ≤ chi := by
  have e1 := eats_lower A S x0 e0 Q0 ps rest e h0 hv hperm hrest hA he
  have e2 := ceilHalfSum_eq S
  omega

/-- Case 4, one phase: `e <= floor(t/2) + sum_Q floor(s/2)`. -/
theorem phase_eats_upper (p : Phase) (hv : PhaseValid p) :
    (p.e : ℤ) ≤ (p.t : ℤ) / 2 + floorHalfSum p.Q := by
  have h1 := sumSub2_add_length_le_floor p.Q
  unfold PhaseValid at hv
  omega

/-- Case 4, phase 0: `e0 <= sum_Q0 floor(s/2)`. -/
theorem phase0_eats_upper (x0 e0 : ℕ) (Q0 : List ℕ)
    (h0 : (x0 : ℤ) + 2 * (e0 : ℤ) = 1 + sumSub2 Q0) :
    (e0 : ℤ) ≤ floorHalfSum Q0 := by
  have h1 := sumSub2_add_length_le_floor Q0
  omega

theorem phases_eats_upper (ps : List Phase) (hv : ∀ p ∈ ps, PhaseValid p) :
    sumE ps ≤ floorHalfSum (openedSizes ps) := by
  induction ps with
  | nil => simp [sumE, floorHalfSum, openedSizes]
  | cons p ps ih =>
    have h1 := phase_eats_upper p (hv p (by simp))
    have h2 := ih (fun q hq => hv q (by simp [hq]))
    rw [sumE_cons, openedSizes_cons, floorHalfSum_cons, floorHalfSum_append]
    omega

/-- Case 4: all non-singletons are opened in phases `0..j` and `chi = A + sum s - e` with
`e = e0 + sum e_i`; then `chi >= A + sum ceil(s/2) = P`. -/
theorem case4_lower (A : ℕ) (S : List ℕ) (x0 e0 : ℕ) (Q0 : List ℕ) (ps : List Phase) (chi : ℤ)
    (h0 : (x0 : ℤ) + 2 * (e0 : ℤ) = 1 + sumSub2 Q0)
    (hv : ∀ p ∈ ps, PhaseValid p)
    (hperm : S.Perm (Q0 ++ openedSizes ps))
    (hchi : (A : ℤ) + sizeSum S - ((e0 : ℤ) + sumE ps) ≤ chi) :
    (A : ℤ) + ceilHalfSum S ≤ chi := by
  have e1 : floorHalfSum S = floorHalfSum Q0 + floorHalfSum (openedSizes ps) := by
    rw [floorHalfSum_perm S _ hperm, floorHalfSum_append]
  have e2 := sizeSum_eq S
  have e3 := phase0_eats_upper x0 e0 Q0 h0
  have e4 := phases_eats_upper ps hv
  omega

end PoolPhases

#print axioms PoolPhases.h
#print axioms PoolPhases.h_two_le
#print axioms PoolPhases.h_two_ge
#print axioms PoolPhases.h_parity
#print axioms PoolPhases.h_eq_ceil
#print axioms PoolPhases.h_three
#print axioms PoolPhases.h_ge_one
#print axioms PoolPhases.sumSub2
#print axioms PoolPhases.excess
#print axioms PoolPhases.floorHalfSum
#print axioms PoolPhases.ceilHalfSum
#print axioms PoolPhases.sizeSum
#print axioms PoolPhases.sumSub2_nil
#print axioms PoolPhases.sumSub2_cons
#print axioms PoolPhases.excess_cons
#print axioms PoolPhases.floorHalfSum_cons
#print axioms PoolPhases.ceilHalfSum_cons
#print axioms PoolPhases.sizeSum_cons
#print axioms PoolPhases.excess_append
#print axioms PoolPhases.floorHalfSum_append
#print axioms PoolPhases.excess_perm
#print axioms PoolPhases.floorHalfSum_perm
#print axioms PoolPhases.two_excess_add_length_le
#print axioms PoolPhases.sumSub2_le
#print axioms PoolPhases.sumSub2_add_length_le_floor
#print axioms PoolPhases.ceilHalfSum_eq
#print axioms PoolPhases.sizeSum_eq
#print axioms PoolPhases.excess_nonneg
#print axioms PoolPhases.excess_triples
#print axioms PoolPhases.Phase
#print axioms PoolPhases.PhaseValid
#print axioms PoolPhases.phase_slack
#print axioms PoolPhases.phase_parity
#print axioms PoolPhases.phase_slack_nonneg
#print axioms PoolPhases.phase_ineq
#print axioms PoolPhases.phase0_slack
#print axioms PoolPhases.phase0_slack_nonneg
#print axioms PoolPhases.phase0_ineq
#print axioms PoolPhases.phase0_empty
#print axioms PoolPhases.sumE
#print axioms PoolPhases.sumX
#print axioms PoolPhases.phaseExcess
#print axioms PoolPhases.openedSizes
#print axioms PoolPhases.sumE_cons
#print axioms PoolPhases.sumX_cons
#print axioms PoolPhases.phaseExcess_cons
#print axioms PoolPhases.openedSizes_cons
#print axioms PoolPhases.excess_openedSizes
#print axioms PoolPhases.phases_sum
#print axioms PoolPhases.eats_lower
#print axioms PoolPhases.global_P_minus_two
#print axioms PoolPhases.phase_eats_upper
#print axioms PoolPhases.phase0_eats_upper
#print axioms PoolPhases.phases_eats_upper
#print axioms PoolPhases.case4_lower
