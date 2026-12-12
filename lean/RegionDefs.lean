import SketchLimit
import Mathlib.LinearAlgebra.Dimension.Finrank

noncomputable section
open Classical Finset SketchLimit
namespace SketchRegion

variable {V : Type} [AddCommGroup V] [Module Bit V] {n k : ℕ}

def out (p : ℝ) (A : Cube n →ₗ[Bit] V) (y : V) : ℝ :=
  ∑ x, if A x = y then mass p x else 0

def step (p : ℝ) (c : V) (P : V → ℝ) (y : V) :=
  (1-p)*P y + p*P (y+c)

def wt (x : Cube n) := (univ.filter fun i => x i ≠ 0).card

def off (h w : Cube n) := (univ.filter fun i => h i ≠ 0 ∧ w i = 0).card

def Fork (k : ℕ) (h w : Cube n) : Prop :=
  3 * off h w + 1 ≤ k ∧ off h w + wt w ≤ k + 1

def Good (k : ℕ) (A : Cube n →ₗ[Bit] V) (c : V) : Prop :=
  (∃ h, A h = c ∧ 2 * wt h ≤ k) ∨ (∃ h w, A h = c ∧ A w = 0 ∧ Fork k h w)

def Gate (k : ℕ) (a b : ℝ) : Prop :=
  0 < a ∧ a < b ∧ b < 1/2 ∧ g k a ≤ g k b

def beta (a _b : ℝ) : ℝ := 1 - 2*a

def Sim {Y : Type} [Fintype Y] (k : ℕ) (a b : ℝ) (P Q : Y → ℝ) : Prop :=
  ∃ K : Cube k → Y → ℝ, (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y = 1) ∧
    (∀ y, ∑ x, mass a x * K x y = P y) ∧ (∀ y, ∑ x, mass b x * K x y = Q y)

end SketchRegion
