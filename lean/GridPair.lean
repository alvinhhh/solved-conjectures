import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Two sets of pairs for distinct-threshold tests on a refinement of the six-cell grid. -/

namespace GridScale

/-- The number of thresholds reached has increments zero or one. -/
def Steps (u : ℕ → ℕ) : Prop :=
  ∀ i, u i ≤ u (i+1) ∧ u (i+1) ≤ u i + 1

/-- v records admissible lower bounds on each antidiagonal. -/
def Test (k m : ℕ) (u v : ℕ → ℕ) : Prop :=
  u 0 = 0 ∧ Steps u ∧ ∀ i j t : ℕ, i < k*m → j < k*m → t+1 < 2*k →
    i+j+1 = (t+1)*m → v t ≤ u i + u j

def layer (m : ℕ) (u : ℕ → ℕ) (r i : ℕ) : ℕ := u (i*m+r)

def six (x : ℕ → ℕ) : ℕ := x 0 + x 1 + x 2 + x 3 + x 4 + x 5

def pairCost (m : ℕ) (u : ℕ → ℕ) (r : ℕ) : ℕ :=
  six (layer m u r) + six (layer m u (m-1-r))

def PairBound (x y v : ℕ → ℕ) : Prop :=
  ∀ i j : ℕ, i < 6 → j < 6 → v (i+j) ≤ x i + y j

theorem pair_bound {m r : ℕ} {u v : ℕ → ℕ}
    (h : ∀ i j t : ℕ, i < 6*m → j < 6*m → t+1 < 2*6 →
      i+j+1 = (t+1)*m → v t ≤ u i + u j) (hr : r < m) :
    PairBound (layer m u r) (layer m u (m-1-r)) v := by
  intro i j hi hj
  have hi' := Nat.mul_le_mul_right m (show i+1 ≤ 6 by omega)
  have hj' := Nat.mul_le_mul_right m (show j+1 ≤ 6 by omega)
  rw [Nat.add_mul, Nat.one_mul] at hi' hj'
  apply h
  · omega
  · omega
  · omega
  · simp only [Nat.add_mul, Nat.one_mul]
    omega

/-- Six times expectation at the permutation law. -/
def base (v : ℕ → ℕ) : ℕ := 2*v 2 + 2*v 5 + v 7 + v 9

/-- Twelve times expectation at the law of Example 4.2. -/
def exampleLaw (v : ℕ → ℕ) : ℕ := v 1 + 4*v 2 + 2*v 5 + 2*v 7 + 3*v 9

theorem permutation_bound {x y v : ℕ → ℕ} (h : PairBound x y v) :
    base v ≤ six x + six y := by
  have h0 := h 0 2 (by decide) (by decide)
  have h1 := h 1 1 (by decide) (by decide)
  have h2 := h 2 3 (by decide) (by decide)
  have h3 := h 3 4 (by decide) (by decide)
  have h4 := h 4 5 (by decide) (by decide)
  have h5 := h 5 0 (by decide) (by decide)
  unfold base six
  simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5
  omega

theorem seam_bound {x y v : ℕ → ℕ} (h : PairBound x y v)
    (h3 : y 2 ≤ x 3) (h4 : x 4 ≤ y 3 + 1) :
    6*v 2 + 3*v 7 + 3*v 9 ≤ 2*(six x + six y) + 1 := by
  have h02 := h 0 2 (by decide) (by decide)
  have h11 := h 1 1 (by decide) (by decide)
  have h20 := h 2 0 (by decide) (by decide)
  have h34 := h 3 4 (by decide) (by decide)
  have h43 := h 4 3 (by decide) (by decide)
  have h45 := h 4 5 (by decide) (by decide)
  have h52 := h 5 2 (by decide) (by decide)
  have h54 := h 5 4 (by decide) (by decide)
  unfold six
  simp only [Nat.reduceAdd] at h02 h11 h20 h34 h43 h45 h52 h54
  omega

theorem inner_bound {x y v : ℕ → ℕ} (h : PairBound x y v) :
    2*v 1 + 2*v 2 + 4*v 5 + v 7 + 3*v 9 ≤ 2*(six x + six y) := by
  have h01 := h 0 1 (by decide) (by decide)
  have h02 := h 0 2 (by decide) (by decide)
  have h10 := h 1 0 (by decide) (by decide)
  have h11 := h 1 1 (by decide) (by decide)
  have h23 := h 2 3 (by decide) (by decide)
  have h32 := h 3 2 (by decide) (by decide)
  have h34 := h 3 4 (by decide) (by decide)
  have h45 := h 4 5 (by decide) (by decide)
  have h50 := h 5 0 (by decide) (by decide)
  have h54 := h 5 4 (by decide) (by decide)
  unfold six
  simp only [Nat.reduceAdd] at h01 h02 h10 h11 h23 h32 h34 h45 h50 h54
  omega

theorem two_pairs {m r : ℕ} {u v : ℕ → ℕ} (hr : r < m) (hs : Steps u)
    (ha : PairBound (layer m u 0) (layer m u (m-1)) v)
    (hb : PairBound (layer m u r) (layer m u (m-1-r)) v) :
    exampleLaw v ≤ pairCost m u 0 + pairCost m u r := by
  have h3 : layer m u (m-1) 2 ≤ layer m u 0 3 := by
    unfold layer
    rw [show 3*m+0 = 2*m+(m-1)+1 by omega]
    exact (hs _).1
  have h4 : layer m u 0 4 ≤ layer m u (m-1) 3 + 1 := by
    unfold layer
    rw [show 4*m+0 = 3*m+(m-1)+1 by omega]
    exact (hs _).2
  have he := seam_bound ha h3 h4
  have hf := inner_bound hb
  unfold exampleLaw pairCost
  rw [Nat.sub_zero]
  omega

end GridScale

#print axioms GridScale.Steps
#print axioms GridScale.Test
#print axioms GridScale.layer
#print axioms GridScale.six
#print axioms GridScale.pairCost
#print axioms GridScale.PairBound
#print axioms GridScale.pair_bound
#print axioms GridScale.base
#print axioms GridScale.exampleLaw
#print axioms GridScale.permutation_bound
#print axioms GridScale.seam_bound
#print axioms GridScale.inner_bound
#print axioms GridScale.two_pairs
