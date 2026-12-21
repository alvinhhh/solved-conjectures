import AnimalFold
import Mathlib.Algebra.Order.Ring.Int

/-! The sign after pairwise cancellation and the exact conditions for strict positivity. -/

namespace DirectedAnimals.Quota

open Finset
open scoped Classical

def passes (d : ℕ) (p : Duo) : Prop := d ≤ (orient p).1 ∧ (orient p).1 < (orient p).2
def ends (d : ℕ) (p : Duo) : Prop := (orient p).1 < (orient p).2 ∧ d ≤ (orient p).2

def succeeds (d : ℕ) (P : Pops) (k r : ℕ) : Prop :=
  (∀ i < k, passes d (row P i)) ∧ ends d (row P k) ∧ ∀ j < r, d ≤ after P k j

def aligned (d : ℕ) (P : Pops) (i : ℕ) := dir (row P i) * front d P i

variable {P : Pops} {k i d n r : ℕ}

theorem aligned_zero (d : ℕ) (P : Pops) :
    aligned d P 0 = start d (orient (row P 0)) := by
  rw [aligned,front_zero,orient_start d (row P 0),← mul_assoc,dir_sq,one_mul]

theorem aligned_succ (d : ℕ) (P : Pops) (i : ℕ) :
    aligned d P (i+1) =
    aligned d P i * minor d (orient (row P i)) (orient (row P (i+1))) := by
  rw [aligned,front_succ,orient_minor d (row P i),aligned]
  calc
    _ = dir (row P (i+1)) * dir (row P (i+1)) *
        (dir (row P i) * front d P i *
        minor d (orient (row P i)) (orient (row P (i+1)))) := by ring
    _ = _ := by rw [dir_sq,one_mul]

theorem aligned_gain (d : ℕ) (P : Pops) (k r : ℕ) :
    gain d P k r =
      aligned d P k * finish d (orient (row P k)) (after P k 0) * beyond d P k r := by
  rw [gain,orient_finish d (row P k),aligned]
  ring

private theorem mul_ok {a b : ℤ} {U V : Prop} (h : 0 ≤ a ∧ (0 < a ↔ U))
    (g : 0 ≤ b ∧ (0 < b ↔ V)) : 0 ≤ a*b ∧ (0 < a*b ↔ U ∧ V) := by
  refine ⟨mul_nonneg h.1 g.1,?_⟩
  rw [← h.2,← g.2]
  constructor
  · intro e
    rcases eq_or_lt_of_le h.1 with f|f
    · simp [← f] at e
    rcases eq_or_lt_of_le g.1 with j|j
    · simp [← j] at e
    exact ⟨f,j⟩
  exact fun e => mul_pos e.1 e.2

theorem aligned_ok (hd : 0 < d) (h : occupied P (frame k r)) (b : i ≤ k) :
    0 ≤ aligned d P i ∧ (0 < aligned d P i ↔
       (∀ j < i, passes d (row P j)) ∧ (orient (row P i)).1 < (orient (row P i)).2 ∧
       (i = 0 → d ≤ (orient (row P i)).2)) := by
  induction i with
  | zero =>
    rw [aligned_zero]
    simpa using start_ok hd (orient_positive (row_pos h b)) (orient_le _)
  | succ i ih =>
    have t := mul_ok (ih (by omega)) (minor_ok d (orient_le (row P i))
      (orient_le (row P (i+1))) (orient_positive (row_pos h b)))
    rw [aligned_succ]
    refine ⟨t.1, t.2.trans ?_⟩
    constructor
    · rintro ⟨⟨prev,_⟩,a,c,e⟩
      refine ⟨?_,e,by omega⟩
      intro j hj
      rcases eq_or_lt_of_le (show j ≤ i by omega) with rfl|f
      · exact ⟨a,c⟩
      exact prev j f
    rintro ⟨prev,e⟩
    obtain ⟨u,v⟩ := prev i (by omega)
    exact ⟨⟨fun j hj => prev j (by omega),v,fun _ => by omega⟩,u,v,e.1⟩

theorem beyond_ok (d : ℕ) (h : occupied P (frame k r)) (b : i ≤ r) :
    0 ≤ beyond d P k i ∧ (0 < beyond d P k i ↔ ∀ j < i, d ≤ after P k j) := by
  induction i with
  | zero => simp [beyond]
  | succ i ih =>
    have z := after_pos h b
    have a : 0 ≤ (ways d (after P k i) (after P k (i+1)) : ℤ) ∧
        (0 < (ways d (after P k i) (after P k (i+1)) : ℤ) ↔ d ≤ after P k i) := by
      by_cases u : d ≤ after P k i
      · have m := ways_pos u (after P k (i+1))
        omega
      rw [too_few (lt_of_not_ge u) z]
      omega
    have t := mul_ok (ih (by omega)) a
    rw [beyond,prod_range_succ]
    refine ⟨t.1,t.2.trans ?_⟩
    constructor
    · rintro ⟨p,q⟩ j hj
      rcases eq_or_lt_of_le (show j ≤ i by omega) with rfl|f
      · exact q
      exact p j f
    exact fun g => ⟨fun j hj => g j (by omega),g i (by omega)⟩

theorem gain_ok (hd : 0 < d) (h : occupied P (frame k r)) :
    0 ≤ gain d P k r ∧ (0 < gain d P k r ↔ succeeds d P k r) := by
  have a := aligned_ok hd h (le_refl k)
  have b := finish_ok d (orient_le (row P k)) (after_pos h (Nat.zero_le _))
  have g := mul_ok (mul_ok a b) (beyond_ok d h (le_refl r))
  rw [aligned_gain]
  refine ⟨g.1,g.2.trans ?_⟩
  exact ⟨fun v => ⟨v.1.1.1,v.1.2,v.2⟩,
    fun v => ⟨⟨⟨v.1,v.2.1.1,fun _ => v.2.1.2⟩,v.2.1⟩,v.2.2⟩⟩

theorem conditional_gain (hd : 0 < d) (mass : Pops → ℤ) (k n r : ℕ)
    (symm : ∀ j ≤ k, ∀ P, mass (flip j P) = mass P) (pos : ∀ P, 0 ≤ mass P) :
    0 ≤ ∑ P ∈ profiles (frame k r) n, mass P*((rooted d P 1 : ℤ)-rooted d P 0) := by
  have e : (0 : ℤ) < 2^(k+1) := pow_pos (by decide) _
  apply (mul_nonneg_iff_of_pos_left e).mp
  rw [← reflection_sum hd mass k n r symm]
  exact sum_nonneg fun P hp => mul_nonneg (pos P) (gain_ok hd (mem_profiles.mp hp).1).1

end DirectedAnimals.Quota
