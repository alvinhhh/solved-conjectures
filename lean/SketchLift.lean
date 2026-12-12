import SketchLimit

/-! # Reduction between paired sketches and individual noise laws -/

noncomputable section
namespace SketchLimit

variable {k n : ℕ} {p q : ℝ}

/-- Expectation of a test of the single observation `A Z`. -/
def noise (A : Sketch n k) (r : ℝ) (f : Cube k → ℝ) : ℝ :=
  ∑ z, mass r z * f (A.map z)

/-- A common stochastic kernel simulates the target noise law at both parameters. -/
def NoiseDominates (p q : ℝ) (A C : Sketch n k) : Prop :=
  ∃ K : Cube k → Cube k → ℝ, (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y = 1) ∧
    ∀ r ∈ ({p, q} : Set ℝ), ∀ f : Cube k → ℝ,
      noise C r f = noise A r (fun x => ∑ y, K x y * f y)

private theorem twice_zero (z : Cube n) : z + z = 0 := by
  have h : ∀ b : Bit, b + b = 0 := by decide
  exact funext fun i => h (z i)

/-- Feed the observed noise into the first coordinate and draw a fresh uniform word. -/
private def spread (A B : Sketch n k) (f : Output k → ℝ) (y : Cube k) : ℝ :=
  (Fintype.card (Cube n) : ℝ)⁻¹ *
    ∑ w : Cube n, f (A.map w + y, B.map w)

private def decode (t : Output k) : Cube k := t.1 + t.2

private theorem decode_pair (x y : Cube k) : decode (x + y, x) = y := by
  change x + y + x = y
  rw [add_right_comm, twice_zero, zero_add]

/-- For fixed noise, translation from the input word to the second word is a permutation. -/
private theorem experiment_spread (A B : Sketch n k) (r : ℝ) (f : Output k → ℝ) :
    experiment A B r f = noise A r (spread A B f) := by
  unfold experiment noise spread
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  congr 2
  rw [← Equiv.sum_comp (Equiv.addRight z) (fun w => f (A.map w + A.map z, B.map w))]
  refine Finset.sum_congr rfl fun x _ => ?_
  change f (A.map x, B.map (x + z)) = f (A.map (x + z) + A.map z, B.map (x + z))
  rw [map_add A.map, add_assoc, twice_zero, add_zero]

private theorem spread_decode (A : Sketch n k) (f : Cube k → ℝ) (x : Cube k) :
    spread A A (fun t => f (decode t)) x = f x := by
  simp only [spread, decode_pair, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by positivity) _

/-- Adding the paired outputs recovers the sketch of the noise. -/
theorem experiment_add (A : Sketch n k) (r : ℝ) (f : Cube k → ℝ) :
    experiment A A r (fun t => f (t.1 + t.2)) = noise A r f := by
  rw [experiment_spread]
  exact congrArg (noise A r) (funext (spread_decode A f))

/-- A uniform auxiliary word can be used both before and after a stochastic kernel. -/
private theorem randomized_kernel {α β γ δ : Type} [Fintype γ] [Fintype δ]
    (a : α → Cube n → β) (K : β → γ → ℝ) (g : Cube n → γ → δ)
    (hK : ∀ x y, 0 ≤ K x y) (hs : ∀ x, ∑ y, K x y = 1) :
    ∃ L : α → δ → ℝ, (∀ x t, 0 ≤ L x t) ∧ (∀ x, ∑ t, L x t = 1) ∧
      ∀ x (f : δ → ℝ), (∑ t, L x t * f t) =
        (Fintype.card (Cube n) : ℝ)⁻¹ *
          ∑ w : Cube n, ∑ y, K (a x w) y * f (g w y) := by
  classical
  let L := fun x t => (Fintype.card (Cube n) : ℝ)⁻¹ *
    ∑ w : Cube n, ∑ y, if g w y = t then K (a x w) y else 0
  have pull (x : α) (f : δ → ℝ) : (∑ t, L x t * f t) =
      (Fintype.card (Cube n) : ℝ)⁻¹ *
        ∑ w : Cube n, ∑ y, K (a x w) y * f (g w y) := by
    simp only [L, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
    simp [ite_mul]
  refine ⟨L, ?_, ?_, pull⟩
  · intro x t
    apply mul_nonneg (by positivity)
    refine Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun y _ => ?_
    split
    · exact hK _ _
    · exact le_rfl
  · intro x
    have H := pull x (fun _ => 1)
    simp only [mul_one, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at H
    rw [H]
    exact inv_mul_cancel₀ (by positivity)

/-- Decode the diagonal source, simulate `C Z`, then return `(C W + Y, D W)`. -/
theorem NoiseDominates.lift {A C : Sketch n k} (hd : NoiseDominates p q A C)
    (D : Sketch n k) : Dominates p q A A C D := by
  obtain ⟨K, hK, hs, sim⟩ := hd
  obtain ⟨L, hL, ht, pull⟩ := randomized_kernel (fun t _ => decode t) K
    (fun w y => (C.map w + y, D.map w)) hK hs
  let M : Channel k := ⟨L, hL, ht⟩
  refine ⟨M, fun r hr f => ?_⟩
  rw [experiment_spread, experiment_spread, sim r hr]
  congr 1
  funext x
  have eq : M.pull f = fun t => ∑ y, K (decode t) y * spread C D f y := by
    funext t
    change (∑ u, L t u * f u) = _
    rw [pull, Finset.sum_comm]
    simp only [spread, Finset.mul_sum, mul_left_comm (K _ _) (Fintype.card (Cube n) : ℝ)⁻¹]
  rw [eq, spread_decode A (fun u => ∑ y, K u y * spread C D f y)]

theorem lift_kernel (h : k ≤ n) (C D : Sketch n k)
    (K : Cube k → Cube k → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hs : ∀ x, ∑ y, K x y = 1)
    (hsim : ∀ r ∈ ({p, q} : Set ℝ), ∀ f : Cube k → ℝ,
      (∑ z, mass r z * f (C.map z)) = ∑ x, mass r x * ∑ y, K x y * f y) :
    Dominates p q (truncation h) (truncation h) C D := by
  apply NoiseDominates.lift
  refine ⟨K, hK, hs, fun r hr f => ?_⟩
  exact (hsim r hr f).trans (truncation_marginal h r (fun x => ∑ y, K x y * f y)).symm

/-- Simulate the source pair from `A Z`, apply the paired channel, then add the outputs. -/
theorem Dominates.toNoise {A B C : Sketch n k} (hd : Dominates p q A B C C) :
    NoiseDominates p q A C := by
  obtain ⟨M, sim⟩ := hd
  obtain ⟨L, hL, ht, pull⟩ := randomized_kernel (fun x w => (A.map w + x, B.map w))
    M.weight (fun _ t => decode t) M.nonneg M.total
  refine ⟨L, hL, ht, fun r hr f => ?_⟩
  rw [← experiment_add, sim r hr, experiment_spread]
  congr 1
  exact funext fun x => (pull x f).symm

theorem diagonal_dominates_iff (A C : Sketch n k) :
    Dominates p q A A C C ↔ NoiseDominates p q A C :=
  ⟨Dominates.toNoise, fun h => h.lift C⟩

def GreatestPair (p q : ℝ) (A B : Sketch n k) : Prop :=
  ∀ C D : Sketch n k, Dominates p q A B C D

def GreatestNoise (p q : ℝ) (A : Sketch n k) : Prop :=
  ∀ C : Sketch n k, NoiseDominates p q A C

theorem GreatestPair.toNoise {A B : Sketch n k} (h : GreatestPair p q A B) :
    GreatestNoise p q A :=
  fun C => (h C C).toNoise

theorem diagonal_greatest_iff (A : Sketch n k) :
    GreatestPair p q A A ↔ GreatestNoise p q A :=
  ⟨GreatestPair.toNoise, fun h C D => (h C).lift D⟩

/-- Any greatest pair yields a greatest individual sketch and conversely. -/
theorem exists_greatest_iff (n k : ℕ) (p q : ℝ) :
    (∃ A B : Sketch n k, GreatestPair p q A B) ↔
      ∃ A : Sketch n k, GreatestNoise p q A := by
  constructor
  · rintro ⟨A, B, h⟩
    exact ⟨A, h.toNoise⟩
  · rintro ⟨A, h⟩
    exact ⟨A, A, (diagonal_greatest_iff A).mpr h⟩

theorem best_iff_greatest_noise (h : k ≤ n) :
    Best h p q ↔ GreatestNoise p q (truncation h) :=
  diagonal_greatest_iff (truncation h)

theorem noise_truncation (h : k ≤ n) (r : ℝ) (f : Cube k → ℝ) :
    noise (truncation h) r f = ∑ x, mass r x * f x :=
  truncation_marginal h r f

theorem truncation_add (h : k ≤ n) (r : ℝ) (f : Cube k → ℝ) :
    experiment (truncation h) (truncation h) r (fun t => f (t.1 + t.2)) =
      ∑ x, mass r x * f x := by
  rw [experiment_add, noise_truncation]

#print axioms lift_kernel
#print axioms experiment_add
#print axioms truncation_add
#print axioms NoiseDominates.lift
#print axioms Dominates.toNoise
#print axioms diagonal_dominates_iff
#print axioms diagonal_greatest_iff
#print axioms exists_greatest_iff
#print axioms best_iff_greatest_noise
#print axioms noise_truncation

end SketchLimit
