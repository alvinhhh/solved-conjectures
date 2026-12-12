import StreamVariance
import StreamRate
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pi.Basic

/-! Moving the constant and linear coefficients changes the residue at
one index by any prescribed amount while fixing any second index. -/
noncomputable section
namespace BinomialRows.Stream
open Finset
variable {d P ℓ n : ℕ}

def tilt (d : ℕ) (b m : ZMod P) : Column d P :=
  fun i => if i.val = 0 then b else if i.val = 1 then m else 0

theorem raw_tilt [NeZero P] (hd : 1 ≤ d) (n i : ℕ) (c : Column d P) (b m : ZMod P) :
    (raw n (c + tilt d b m) i : ZMod P) = raw n c i + (b + m*i) := by
  cases d with
  | zero => omega
  | succ d =>
    have hh (k : Fin d) : coeff n (c + tilt (d+1) b m) k.succ.succ = coeff n c k.succ.succ := by
      simp [coeff,tilt]
    have h0 (t : Column (d+1) P) : (coeff n t 0 : ZMod P) = t 0 := by
      simp [coeff,scale]
    have h1 (t : Column (d+1) P) :
        (coeff n t (0 : Fin (d+1)).succ : ZMod P) = t (0 : Fin (d+1)).succ := by
      simp [coeff,scale]
    simp only [raw,Fin.sum_univ_succ,hh,Nat.cast_add,Nat.cast_mul,h0,h1,Fin.val_zero,
      Fin.val_succ,pow_zero,mul_one,Pi.add_apply]
    simp only [tilt,Fin.val_succ,Fin.val_zero,ite_true,zero_ne_one,one_ne_zero,
      ite_false,Nat.zero_add,pow_one]
    ring

variable {α : Type*} {z : α}
def residues (n a ℓ : ℕ) (j : Other z) (i : Fin ℓ) (c : Grid z d P) : ZMod P :=
  raw n (c j) (a+i.val)

theorem residues_mobile [Fact P.Prime] (hd : 1 ≤ d) (j : Other z)
    {a : ℕ} (he : a+ℓ ≤ n) (hp : n < P) :
    PairMoves (residues (P:=P) (d:=d) n a ℓ j) := by
  constructor
  · intro i t
    let e : Equiv.Perm (Grid z d P) := Equiv.addRight (fun _ => tilt d t 0)
    refine ⟨e,fun c => ?_⟩
    change (raw n (c j + tilt d t 0) (a+i.val) : ZMod P) = raw n (c j) (a+i.val) + t
    rw [raw_tilt hd,zero_mul,add_zero]
  · intro i k hik t
    let x := ((a+i.val : ℕ) : ZMod P)
    let y := ((a+k.val : ℕ) : ZMod P)
    have hxy : x ≠ y := by
      intro h
      have hx := congrArg ZMod.val h
      unfold x y at hx
      rw [ZMod.val_natCast_of_lt (by omega : a+i.val < P),
        ZMod.val_natCast_of_lt (by omega : a+k.val < P)] at hx
      exact hik (Fin.ext (by omega))
    let m := t/(x-y)
    let b := -(m*y)
    have hm : m * (x-y) = t := div_mul_cancel₀ t (sub_ne_zero.mpr hxy)
    have hx : b + m*x = t := by unfold b; rw [← hm]; ring
    have hy : b + m*y = 0 := neg_add_cancel _
    let e : Equiv.Perm (Grid z d P) := Equiv.addRight (fun _ => tilt d b m)
    refine ⟨e,fun c => ?_⟩
    constructor
    · change (raw n (c j + tilt d b m) (a+i.val) : ZMod P) = raw n (c j) (a+i.val) + t
      rw [raw_tilt hd,hx]
    · change (raw n (c j + tilt d b m) (a+k.val) : ZMod P) = raw n (c j) (a+k.val)
      rw [raw_tilt hd,hy,add_zero]

end BinomialRows.Stream

#print axioms BinomialRows.Stream.tilt
#print axioms BinomialRows.Stream.raw_tilt
#print axioms BinomialRows.Stream.residues
#print axioms BinomialRows.Stream.residues_mobile
