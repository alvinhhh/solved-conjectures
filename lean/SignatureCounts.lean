import Mathlib.Data.Nat.Choose.Basic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
namespace LifeSignature
abbrev State := Bool × Bool × Bool × Bool × Bool × Bool
abbrev System := State → Bool
def bits : List Bool := [false, true]
def states : List State :=
  bits.flatMap fun a => bits.flatMap fun b => bits.flatMap fun c =>
    bits.flatMap fun d => bits.flatMap fun e => bits.map fun f => (a,b,c,d,e,f)

theorem exhaustive (s : State) : s ∈ states := by
  rcases s with ⟨a,b,c,d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem once : states.Nodup := by decide +kernel

def up : State → Nat
  | (a,b,c,d,e,f) => a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat

def change (s : State) (i : Nat) (v : Bool) : State :=
  let (a,b,c,d,e,f) := s
  match i with
  | 0 => (v,b,c,d,e,f)
  | 1 => (a,v,c,d,e,f)
  | 2 => (a,b,v,d,e,f)
  | 3 => (a,b,c,v,e,f)
  | 4 => (a,b,c,d,v,f)
  | _ => (a,b,c,d,e,v)

def coherent (w : System) : Bool :=
  !(w (false,false,false,false,false,false)) && w (true,true,true,true,true,true) &&
  (List.range 6).all (fun i =>
    states.all (fun s => !(w (change s i false)) || w (change s i true)) &&
    states.any (fun s => !(w (change s i false)) && w (change s i true)))

def prefixSys : System := fun s =>
  let (a,b,c,d,_,_) := s
  a && ((b && c && d) || decide (5 ≤ up s))

def dual (w : System) : System
  | (a,b,c,d,e,f) => !(w (!a,!b,!c,!d,!e,!f))

def middleSys : System := fun s =>
  let (a,b,c,_,_,_) := s
  (a && b && c) || decide (4 ≤ up s)

/-- Failure orders surviving k removals, with k! (6-k)! orders per surviving set. -/
def alive (w : System) (k : Nat) : Nat :=
  (states.filter (fun s => (up s == 6-k) && w s)).length *
    k.factorial * (6-k).factorial

def mass (w : System) (i : Nat) : Nat := alive w (i-1) - alive w i
def masses (w : System) : List Nat := ([1,2,3,4,5,6] : List Nat).map (mass w)

def support (w : System) (j k : Nat) : Bool :=
  ([1,2,3,4,5,6] : List Nat).all (fun i =>
    decide (0 < mass w i) == (decide (j ≤ i) && decide (i ≤ k)))

def forward (w : System) : Prop := ∀ i j : Nat, 1 ≤ i → i < j → j ≤ 6 →
  0 < alive w (i-1) → 0 < alive w (j-1) →
  (7-i) * mass w i * alive w (j-1) ≤ (7-j) * mass w j * alive w (i-1)

def backward (w : System) : Prop := ∀ i j : Nat, 1 ≤ i → i < j → j ≤ 6 →
  0 < 720 - alive w i → 0 < 720 - alive w j →
  j * mass w j * (720 - alive w i) ≤ i * mass w i * (720 - alive w j)

theorem prefix_data : coherent prefixSys = true ∧ support prefixSys 1 3 = true ∧
    masses prefixSys = [120,552,48,0,0,0] := by decide +kernel

theorem suffix_data : coherent (dual prefixSys) = true ∧ support (dual prefixSys) 4 6 = true ∧
    masses (dual prefixSys) = [0,0,0,48,552,120] := by decide +kernel

theorem middle_data : coherent middleSys = true ∧ support middleSys 3 4 = true ∧
    masses middleSys = [0,0,684,36,0,0] := by decide +kernel

theorem conjecture_nine_false :
    ∃ w : System, coherent w = true ∧ support w 1 3 = true ∧ ¬ forward w := by
  refine ⟨prefixSys, prefix_data.1, prefix_data.2.1, fun h => ?_⟩
  have e := h 2 3 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact absurd e (by decide +kernel)

theorem conjecture_ten_false :
    ∃ w : System, coherent w = true ∧ support w 4 6 = true ∧ ¬ backward w := by
  refine ⟨dual prefixSys, suffix_data.1, suffix_data.2.1, fun h => ?_⟩
  have e := h 4 5 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact absurd e (by decide +kernel)

#print axioms exhaustive
#print axioms once
#print axioms prefix_data
#print axioms suffix_data
#print axioms middle_data
#print axioms conjecture_nine_false
#print axioms conjecture_ten_false
end LifeSignature
