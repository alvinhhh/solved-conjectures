import IVTak
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace Inverse

private theorem grid_step {n : ℕ} {x : ℝ} (g : Grid (n+1) x) : Grid n (2*x) := by
  obtain ⟨j,hj⟩ := g
  exact ⟨j,by rw [← hj, pow_succ]; ring⟩

private theorem grid_four {n : ℕ} {x : ℝ} (g : Grid n x) : Grid n (4*x) := by
  obtain ⟨j,hj⟩ := g
  refine ⟨4*j, ?_⟩
  push_cast
  rw [← hj]
  ring

private theorem grid_reflect {n : ℕ} {x : ℝ} (g : Grid n x) : Grid n (1-x) := by
  obtain ⟨j,hj⟩ := g
  refine ⟨2^n-j, ?_⟩
  push_cast
  rw [← hj]
  ring

private theorem grid_rescale {n : ℕ} {x : ℝ} (g : Grid (n+1) x) :
    Grid n (2-4*x) := by
  obtain ⟨j,hj⟩ := g
  refine ⟨2*2^n-2*j, ?_⟩
  push_cast
  rw [← hj, pow_succ]
  ring

private theorem tak_zero (n : ℕ) : tak n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tak, nearInt, ih]

private theorem expand_sum (n : ℕ) (x : ℝ) :
    tak (n+1) x = 2*nearInt x + tak n (2*x)/2 := by rw [tak]

-- Once all the remaining distances to integers vanish we can expand the
-- first terms even on grids with exponent zero or one.
private theorem pad {n : ℕ} {x : ℝ} (g : Grid n x) (k : ℕ) :
    tak (n+k) x = tak n x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨j,hj⟩ := g
    simp only [pow_zero, mul_one] at hj
    have h := tak_shift k 0 j
    rw [zero_add, tak_zero] at h
    rw [zero_add, hj, h]
    rfl
  | succ n ih =>
    rw [Nat.succ_add, expand_sum (n+k), expand_sum n, ih (grid_step g)]

private theorem first_term {n : ℕ} {x : ℝ} (g : Grid n x)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/2) : 2*x ≤ tak n x := by
  rw [← pad g 1, tak, near_low hx hx1]
  linarith [tak_nonneg n (2*x)]

private theorem two_low {n : ℕ} {x : ℝ} (g : Grid n x)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/4) :
    tak n x = 4*x + tak n (4*x)/4 := by
  rw [← pad g 2, expand_sum (n+1), expand_sum n, near_low hx (by linarith),
    near_low (x:=2*x) (by linarith) (by linarith), show 2*(2*x)=4*x by ring]
  ring

private theorem two_mid {n : ℕ} {x : ℝ} (g : Grid n x)
    (hx : 1/4 ≤ x) (hx1 : x ≤ 1/2) :
    tak n x = 1 + tak n (2-4*x)/4 := by
  have hf : tak n (2-4*x) = tak n (4*x) := by
    rw [show 2-4*x = -(4*x) + ((2:ℤ):ℝ) by push_cast; ring, tak_shift, tak_neg]
  rw [← pad g 2, expand_sum (n+1), expand_sum n, near_low (by linarith) hx1,
    near_high (x:=2*x) (by linarith) (by linarith), show 2*(2*x)=4*x by ring, hf]
  ring

private theorem quarter {n : ℕ} {x : ℝ} (g : Grid n x)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/4) : 4*x ≤ tak n x := by
  rw [two_low g hx hx1]
  linarith [tak_nonneg n (4*x)]

private theorem central {n : ℕ} {x : ℝ} (g : Grid n x)
    (hx : 1/4 ≤ x) (hx1 : x ≤ 3/4) : 1 ≤ tak n x := by
  by_cases h : x ≤ 1/2
  · rw [two_mid g hx h]
    linarith [tak_nonneg n (2-4*x)]
  · rw [← tak_flip n x, two_mid (grid_reflect g) (by linarith) (by linarith)]
    linarith [tak_nonneg n (2-4*(1-x))]

theorem tak_middle {n : ℕ} {x : ℝ} (g : Grid n x) (hx : 3/16 ≤ x) (hx1 : x ≤ 1) :
    min 1 (4*(1-x)) ≤ tak n x := by
  by_cases h : x ≤ 1/4
  · have q := quarter (grid_reflect (grid_four g)) (by linarith) (by linarith)
    rw [tak_flip] at q
    rw [two_low g (by linarith) h]
    exact (min_le_left _ _).trans (by linarith)
  by_cases h' : x ≤ 3/4
  · exact (min_le_left _ _).trans (central g (by linarith) h')
  · rw [← tak_flip n x]
    exact (min_le_right _ _).trans (quarter (grid_reflect g) (by linarith) (by linarith))

-- On the central quarter the rescaling x ↦ 2−4x fixes 2/5 and
-- exchanges the two linear bounds, reducing the grid exponent.
private theorem peak {n : ℕ} {x : ℝ} (g : Grid n x) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    min (4*x-4/15) (44/15-4*x) ≤ tak n x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨j,hj⟩ := g
    simp only [pow_zero, mul_one] at hj
    rw [hj] at hx hx1 ⊢
    have h₀ : (0:ℤ) ≤ j := by exact_mod_cast hx
    have h₁ : j ≤ (1:ℤ) := by exact_mod_cast hx1
    rcases (show j=0 ∨ j=1 by omega) with rfl | rfl <;> norm_num [tak, min_def]
  | succ n ih =>
    by_cases h : x ≤ 1/4
    · exact (min_le_left _ _).trans (by linarith [quarter g hx h])
    by_cases h' : x ≤ 1/2
    · have gs := grid_rescale g
      have p := ih gs (by linarith) (by linarith)
      rw [two_mid g (by linarith) h', pad gs 1]
      rcases min_le_iff.mp p with p | p
      · exact (min_le_right _ _).trans (by linarith)
      · exact (min_le_left _ _).trans (by linarith)
    · have p := tak_middle g (by linarith) hx1
      apply (min_le_right _ _).trans
      rcases min_le_iff.mp p with p | p <;> linarith

theorem tak_lower {n : ℕ} {x : ℝ} (g : Grid n x) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    min (8*x - 4/15) (min (14/15) (3*(1-x))) ≤ tak n x := by
  by_cases h : x ≤ 1/8
  · have q := first_term (grid_four g) (by linarith) (by linarith)
    rw [two_low g hx (by linarith)]
    exact (min_le_left _ _).trans (by linarith)
  by_cases h' : 3/16 ≤ x
  · have p := tak_middle g h' hx1
    apply (min_le_right _ _).trans
    rcases min_le_iff.mp p with p | p
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  · have gr := grid_reflect (grid_four g)
    have gs : Grid n (2-4*(1-4*x)) := by
      obtain ⟨j,hj⟩ := grid_four gr
      refine ⟨2*2^n-j, ?_⟩
      push_cast
      rw [← hj]
      ring
    have p := peak gs (by linarith) (by linarith)
    rw [two_low g hx (by linarith), ← tak_flip n (4*x),
        two_mid gr (by linarith) (by linarith)]
    rcases min_le_iff.mp p with p | p
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))

end Inverse

#print axioms Inverse.tak_middle
#print axioms Inverse.tak_lower
