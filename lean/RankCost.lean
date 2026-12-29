import RankGrid

/-! Add the capacities of the elected candidates, ignoring any overlap. -/
set_option autoImplicit false

namespace RankElection
open Finset RankCuts

def cost (s : ℕ) (r : Cut) (g : Zone) (y : Family) : ℕ :=
  match g, y with
  | _, .row => 0
  | none, _ => 29*s
  | some _, .pad => 1
  | some _, .B _ => 0
  | some (some _), .D => if 1 ≤ stage r then 9*s else 0
  | some (some _), .E => if 2 ≤ stage r then 9*s else 0
  | some none, .D => if 1 ≤ stage r then 3*s else 0
  | some none, .E => if 2 ≤ stage r then 12*s else 0

private theorem add_cost {C : Type} (W : Finset C) (f : C → Family)
    (l : Family → ℕ) (r : ℕ) (hrow : l .row = 0) (hb : ∀ i, l (.B i) = r) :
    ∑ c ∈ W, l (f c) = (project f W).b*r + (project f W).d*l .D +
      (project f W).e*l .E + (project f W).p*l .pad := by
  classical
  have single (c : C) : l (f c) =
      (if (f c).isB then r else 0) + (if f c = .D then l .D else 0) +
      (if f c = .E then l .E else 0) + (if f c = .pad then l .pad else 0) := by
    cases f c <;> simp [Family.isB, hrow, hb]
  simp only [single, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, project]

variable {s : ℕ}

theorem cost_pool (W : Finset (Name s)) (r : Cut) :
    ∑ c ∈ W, cost s r none (category c) = (project category W).t * (29*s) := by
  rw [add_cost W category (cost s r none) (29*s) rfl (fun _ => rfl)]
  simp only [Counts.t, Nat.add_mul, cost]

theorem cost_col (W : Finset (Name s)) (r : Cut) (i : Column) :
    ∑ c ∈ W, cost s r (some (some i)) (category c) =
      active (project category W) r * (9*s) + (project category W).p := by
  rw [add_cost W category (cost s r (some (some i))) 0 rfl (fun _ => rfl)]
  cases r <;> simp [active, cost, stage, Nat.add_mul]

theorem cost_z (W : Finset (Name s)) (r : Cut) :
    ∑ c ∈ W, cost s r (some none) (category c) =
      zCapacity s (project category W) r + (project category W).p := by
  rw [add_cost W category (cost s r (some none)) 0 rfl (fun _ => rfl)]
  cases r <;> simp [zCapacity, cost, stage]

end RankElection
