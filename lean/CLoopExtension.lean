import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel

/-! An extension of the ten-element Steiner loop by a cyclic group. -/
namespace CLoopBound

abbrev Base := Fin 10

def star : Base → Base → Base :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![1, 0, 3, 2, 7, 9, 8, 4, 6, 5],
    ![2, 3, 0, 1, 9, 8, 7, 6, 5, 4],
    ![3, 2, 1, 0, 8, 7, 9, 5, 4, 6],
    ![4, 7, 9, 8, 0, 6, 5, 1, 3, 2],
    ![5, 9, 8, 7, 6, 0, 4, 3, 2, 1],
    ![6, 8, 7, 9, 5, 4, 0, 2, 1, 3],
    ![7, 4, 6, 5, 1, 3, 2, 0, 9, 8],
    ![8, 6, 5, 4, 3, 2, 1, 9, 0, 7],
    ![9, 5, 4, 6, 2, 1, 3, 8, 7, 0]]

def shift : Base → Base → ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 1, 0, 1, 0, 0, 1],
    ![0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private theorem origin : ∀ i, star 0 i = i ∧ star i 0 = i ∧
    star i i = 0 ∧ shift 0 i = 0 ∧ shift i 0 = 0 := by decide +kernel

private theorem pairs : ∀ i j, star i (star i j) = j ∧ star (star j i) i = j ∧
    shift i j + shift i (star i j) = shift i i ∧
    shift j i + shift (star j i) i = shift i i := by decide +kernel

/-- The carrier, neutral element, product and inverse. -/
abbrev Carrier (m : ℕ) := ZMod m × Base

variable {m : ℕ}

def unit (m : ℕ) : Carrier m := (0, 0)

def mul (x y : Carrier m) : Carrier m :=
  (x.1 + y.1 + (shift x.2 y.2 : ZMod m), star x.2 y.2)

def rev (x : Carrier m) : Carrier m :=
  (-x.1 - (shift x.2 x.2 : ZMod m), x.2)

structure Laws {X : Type} (e : X) (op : X → X → X) (inv : X → X) : Prop where
  left_id : ∀ a, op e a = a
  right_id : ∀ a, op a e = a
  left : ∀ a, Function.Bijective (op a)
  right : ∀ a, Function.Bijective (fun x => op x a)
  left_inv : ∀ a, op (inv a) a = e
  right_inv : ∀ a, op a (inv a) = e
  c : ∀ x y z, op x (op y (op y z)) = op (op (op x y) y) z

private theorem left_pair (i j : Base) :
    (shift i j : ZMod m) + shift i (star i j) = shift i i := by
  rw [← Int.cast_add, (pairs i j).2.2.1]

private theorem right_pair (i j : Base) :
    (shift j i : ZMod m) + shift (star j i) i = shift i i := by
  rw [← Int.cast_add, (pairs i j).2.2.2]

private theorem inv_left (x y : Carrier m) : mul (rev x) (mul x y) = y := by
  apply Prod.ext
  · change -x.1 - (shift x.2 x.2 : ZMod m) + (x.1 + y.1 + shift x.2 y.2) +
      shift x.2 (star x.2 y.2) = y.1
    rw [← left_pair x.2 y.2]
    abel
  · exact (pairs x.2 y.2).1

private theorem inv_right (x y : Carrier m) : mul (mul y x) (rev x) = y := by
  apply Prod.ext
  · change y.1 + x.1 + (shift y.2 x.2 : ZMod m) + (-x.1 - shift x.2 x.2) +
      shift (star y.2 x.2) x.2 = y.1
    rw [← right_pair x.2 y.2]
    abel
  · exact (pairs x.2 y.2).2.1

private theorem rev_rev (x : Carrier m) : rev (rev x) = x := by
  apply Prod.ext
  · change -(-x.1 - (shift x.2 x.2 : ZMod m)) - shift x.2 x.2 = x.1
    abel
  · rfl

private theorem c_law (x y z : Carrier m) :
    mul x (mul y (mul y z)) = mul (mul (mul x y) y) z := by
  apply Prod.ext
  · simp only [mul, (pairs y.2 z.2).1, (pairs y.2 x.2).2.1]
    have h : (shift y.2 z.2 : ZMod m) + shift y.2 (star y.2 z.2) =
        shift x.2 y.2 + shift (star x.2 y.2) y.2 :=
      (left_pair y.2 z.2).trans (right_pair y.2 x.2).symm
    calc
      _ = x.1 + y.1 + y.1 + z.1 + (shift y.2 z.2 + shift y.2 (star y.2 z.2) : ZMod m) +
          shift x.2 z.2 := by abel
      _ = _ := by rw [h]; abel
  · exact congrArg (star x.2) (pairs y.2 z.2).1 |>.trans
      (congrArg (fun u => star u z.2) (pairs y.2 x.2).2.1).symm

theorem laws (m : ℕ) : Laws (unit m) mul rev := by
  have li : ∀ x : Carrier m, mul (unit m) x = x := by
    rintro ⟨a,i⟩
    simp only [mul, unit, (origin i).1, (origin i).2.2.2.1, Int.cast_zero, zero_add, add_zero]
  have ri : ∀ x : Carrier m, mul x (unit m) = x := by
    rintro ⟨a,i⟩
    simp only [mul, unit, (origin i).2.1, (origin i).2.2.2.2, Int.cast_zero, add_zero]
  refine ⟨li,ri,?_,?_,?_,?_,c_law⟩
  · intro x
    exact ⟨Function.LeftInverse.injective (show Function.LeftInverse (mul (rev x)) (mul x)
      from inv_left x), fun y => ⟨mul (rev x) y, by
        simpa only [rev_rev] using inv_left (rev x) y⟩⟩
  · intro x
    exact ⟨Function.LeftInverse.injective (show Function.LeftInverse
      (fun y => mul y (rev x)) (fun y => mul y x) from inv_right x), fun y =>
        ⟨mul y (rev x), by simpa only [rev_rev] using inv_right (rev x) y⟩⟩
  · intro x
    simpa only [ri] using inv_left x (unit m)
  · intro x
    simpa only [li] using inv_right x (unit m)

end CLoopBound

#print axioms CLoopBound.Base
#print axioms CLoopBound.star
#print axioms CLoopBound.shift
#print axioms CLoopBound.Carrier
#print axioms CLoopBound.unit
#print axioms CLoopBound.mul
#print axioms CLoopBound.rev
#print axioms CLoopBound.Laws
#print axioms CLoopBound.laws
