import ThreeCenters
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Prod

/-! The fresh-trigger example. Heights determine a metric directly. Each
local edge lies between the maximum and the sum of its endpoint heights.
New voter identities have separate leaves one unit from their bases. -/

namespace ThreeCenters.Fresh

inductive Group where
  | fixed (p : ℕ)
  | batch (p d : ℕ)
  | last (j : ℕ)
  | far
  deriving DecidableEq

inductive Node where
  | z (i : ℕ)
  | goal
  | fan (g : Group)
  deriving DecidableEq

inductive Site where
  | side (b : Bool) (x : Node)
  | pin (i : ℕ)
  deriving DecidableEq

abbrev Person := Site × ℕ
abbrev Panel := Finset Site
abbrev Crowd := Finset Person

def unitD (m : ℕ) := m + 1
def baseR (m : ℕ) := m + 200
def apart (m : ℕ) := unitD m * (4 * baseR m)

def Group.height (m : ℕ) : Group → ℕ
  | .fixed _ => 60
  | .batch _ d => rad d
  | .last j => rad j
  | .far => baseR m

def Node.height (m : ℕ) : Node → ℕ
  | .z i => rad i
  | .goal => 100
  | .fan g => g.height m

def fare (m : ℕ) (i : ℕ) : Group → ℕ
  | .fixed p => unitD m * core p i
  | .batch p d => unitD m * helper p d i
  | .last j => unitD m * special j i
  | .far => unitD m * baseR m + (m - i)

def home (m : ℕ) : Group → ℕ
  | .fixed _ => unitD m * 100
  | g => unitD m * (g.height m + 100)

def edge (m : ℕ) : Node → Node → ℕ
  | .z i, .fan g | .fan g, .z i => fare m i g
  | .goal, .fan g | .fan g, .goal => home m g
  | x, y => unitD m * max (x.height m) (y.height m)

def block (m : ℕ) : Site → Site → ℕ
  | .side b x, .side c y => if b = c then edge m x y else apart m
  | _, _ => apart m

def baseDist (m : ℕ) (a b : Site) := if a = b then 0 else block m a b

def leaf (v : Person) := if v.2 = 0 then 0 else 1
def dist (m : ℕ) (v w : Person) :=
  if v = w then 0 else baseDist m v.1 w.1 + leaf v + leaf w
def cost (m : ℕ) (v : Person) (y : Site) := dist m v (y, 0)

def Group.valid (m : ℕ) : Group → Prop
  | .fixed p => p < 4
  | .batch p d => p < 4 ∧ d ≤ m
  | .last i => i ≤ m
  | .far => True

def Node.valid (m : ℕ) : Node → Prop
  | .z i => i ≤ m
  | .goal => True
  | .fan g => g.valid m

def valid (m e : ℕ) : Site → Prop
  | .side _ x => x.valid m
  | .pin i => i ≤ e

def allowed (m e : ℕ) : Site → Prop
  | .side _ (.fan _) => False
  | x => valid m e x

def legal (m e N : ℕ) (v : Person) := valid m e v.1 ∧ v.2 ≤ N

theorem cost_eq (m : ℕ) (v : Person) (y : Site) :
    cost m v y = baseDist m v.1 y + leaf v := by
  unfold cost dist
  split
  · next h => subst v; simp [baseDist,leaf]
  · simp [leaf]

theorem unit_pos (m : ℕ) : 0 < unitD m := Nat.succ_pos _

theorem mul_le_iff (m : ℕ) {a b : ℕ} : unitD m * a ≤ unitD m * b ↔ a ≤ b :=
  Nat.mul_le_mul_left_iff (unit_pos m)

theorem mul_lt_iff (m : ℕ) {a b : ℕ} : unitD m * a < unitD m * b ↔ a < b :=
  Nat.mul_lt_mul_left (unit_pos m)

theorem height_bounds {m : ℕ} {x : Node} (h : x.valid m) :
    0 < x.height m ∧ x.height m ≤ baseR m := by
  cases x with
  | fan g => cases g <;> simp only [Node.valid, Group.valid, Node.height, Group.height,
      rad,baseR] at * <;> omega
  | _ => simp only [Node.valid,Node.height,rad,baseR] at *; omega

private theorem fare_bounds {m i : ℕ} (hi : i ≤ m) (g : Group) :
    unitD m * max (rad i) (g.height m) ≤ fare m i g ∧
      fare m i g ≤ unitD m * (rad i + g.height m) := by
  cases g with
  | far =>
    simp only [Group.height, fare]
    rw [max_eq_right (show rad i ≤ baseR m by unfold rad baseR; omega),
        Nat.mul_add]
    have h := Nat.mul_le_mul_left (unitD m) (show 1 ≤ rad i by unfold rad; omega)
    rw [Nat.mul_one] at h
    unfold unitD at *
    omega
  | _ =>
    simp only [Group.height,fare,mul_le_iff,core,helper,special,phase,rad]
    first | omega | split_ifs <;> omega

theorem edge_symm (m : ℕ) (x y : Node) : edge m x y = edge m y x := by
  cases x <;> cases y <;> simp only [edge,max_comm]

theorem edge_bounds {m : ℕ} {x y : Node} (hx : x.valid m) (hy : y.valid m) :
    unitD m * max (x.height m) (y.height m) ≤ edge m x y ∧
      edge m x y ≤ unitD m * (x.height m + y.height m) := by
  have hhome (g : Group) : unitD m * max 100 (g.height m) ≤ home m g ∧
      home m g ≤ unitD m * (100 + g.height m) := by
    cases g <;> simp only [home,mul_le_iff,Group.height] <;> omega
  cases x <;> cases y
  all_goals first
    | exact fare_bounds hx _
    | exact hhome _
    | rw [max_comm, Nat.add_comm, edge_symm]; exact fare_bounds hy _
    | rw [max_comm, Nat.add_comm, edge_symm]; exact hhome _
    | simp only [edge,mul_le_iff]; omega

end ThreeCenters.Fresh

#print axioms ThreeCenters.Fresh.Group
#print axioms ThreeCenters.Fresh.Node
#print axioms ThreeCenters.Fresh.Site
#print axioms ThreeCenters.Fresh.Person
#print axioms ThreeCenters.Fresh.Panel
#print axioms ThreeCenters.Fresh.Crowd
#print axioms ThreeCenters.Fresh.unitD
#print axioms ThreeCenters.Fresh.baseR
#print axioms ThreeCenters.Fresh.apart
#print axioms ThreeCenters.Fresh.Group.height
#print axioms ThreeCenters.Fresh.Node.height
#print axioms ThreeCenters.Fresh.fare
#print axioms ThreeCenters.Fresh.home
#print axioms ThreeCenters.Fresh.edge
#print axioms ThreeCenters.Fresh.block
#print axioms ThreeCenters.Fresh.baseDist
#print axioms ThreeCenters.Fresh.leaf
#print axioms ThreeCenters.Fresh.dist
#print axioms ThreeCenters.Fresh.cost
#print axioms ThreeCenters.Fresh.Group.valid
#print axioms ThreeCenters.Fresh.Node.valid
#print axioms ThreeCenters.Fresh.valid
#print axioms ThreeCenters.Fresh.allowed
#print axioms ThreeCenters.Fresh.legal
#print axioms ThreeCenters.Fresh.cost_eq
#print axioms ThreeCenters.Fresh.unit_pos
#print axioms ThreeCenters.Fresh.mul_le_iff
#print axioms ThreeCenters.Fresh.mul_lt_iff
#print axioms ThreeCenters.Fresh.height_bounds
#print axioms ThreeCenters.Fresh.edge_symm
#print axioms ThreeCenters.Fresh.edge_bounds
