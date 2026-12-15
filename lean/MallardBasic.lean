import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Presentations of doubled complementary products with one odd generator. -/
namespace Mallard
open Finset
variable {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℕ
abbrev V (n : ℕ) := Vec n × ℕ

def Base (q s : Vec n) (P F : ℕ) : Prop :=
  3 ≤ n ∧ (∀ i, 3 ≤ q i) ∧ (∀ i, 0 < s i) ∧
  (∀ i, s i * q i = P) ∧ (∀ i, Nat.Coprime (q i) (s i)) ∧
  (∀ i j, i ≠ j → q i ∣ s j) ∧
  F + (∑ i, s i) + P = n * P ∧ (∃ a, F = 2*a+1)

def atom (i : Fin n) (t : ℕ) : Vec n := fun j => if j = i then t else 0

def old (s x : Vec n) := ∑ i, s i * x i

def total (s : Vec n) (F : ℕ) (x : V n) := 2*old s x.1 + F*x.2

def packet (q : Vec n) (i : Fin n) : V n := (atom i (q i),0)

def four (q : Vec n) (c : Fin n) : V n :=
  ((fun i => q i - 2) + atom c ((n-2)*q c),0)

def rest (q : Vec n) (i : Fin n) : V n :=
  (fun j => if j = i then 0 else q j - 1,0)

def trades (q : Vec n) (c : Fin n) (x y : V n) : Prop :=
  (x = (0,4) ∧ y = four q c) ∨
  (∃ i, x = (atom i 1,2) ∧ y = rest q i) ∨
  (∃ i j : Fin n, i.val+1 = j.val ∧ x = packet q i ∧ y = packet q j)

/-- Only the displayed pairs may be used, in either direction with a common context. -/
inductive Path (R : V n → V n → Prop) : V n → V n → Prop where
  | refl (x) : Path R x x
  | move {x y} (w : V n) (h : R x y) : Path R (x+w) (y+w)
  | symm {x y} (h : Path R x y) : Path R y x
  | trans {x y z} (h : Path R x y) (k : Path R y z) : Path R x z

def Presents (s : Vec n) (F : ℕ) (R : V n → V n → Prop) : Prop :=
  ∀ x y, Path R x y ↔ total s F x = total s F y

def Minimal (R : V n → V n → Prop) : Prop :=
  ∀ x y, R x y → ¬Path (fun u v => R u v ∧ (u ≠ x ∨ v ≠ y)) x y

theorem old_add (s x y : Vec n) : old s (x+y) = old s x + old s y := by
  simp [old,mul_add,sum_add_distrib]

theorem old_atom (s : Vec n) (i : Fin n) (t : ℕ) :
    old s (atom i t) = s i*t := by simp [old,atom]

theorem total_add (s : Vec n) (F : ℕ) (x y : V n) :
    total s F (x+y) = total s F x + total s F y := by
  simp only [total, Prod.fst_add,Prod.snd_add,old_add]
  ring

variable {q s : Vec n} {P F : ℕ}

theorem correct (a : Base q s P F) (c : Fin n) {x y : V n} (e : trades q c x y) :
    total s F x = total s F y := by
  obtain ⟨hn,hq,_,hp,_,_,hf,_⟩ := a
  have hsum : old s q = n * P := by simp [old,hp,Finset.sum_const]
  rcases e with ⟨rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨i,j,_,rfl,rfl⟩
  · let z : Vec n := fun i => q i-2
    have h1 : z + (fun _ => 2) = q := by funext i; simp only [Pi.add_apply,z];have := hq i;omega
    have h2 : old s z + (∑ i, s i)*2 = n*P := by
      rw [← hsum,← h1,old_add]
      simp [old,Finset.sum_mul]
    have h3 : s c*((n-2)*q c) + 2*P = n*P := by
      rw [mul_left_comm, hp c, ← add_mul,Nat.sub_add_cancel (by omega)]
    have hz : old s 0 = 0 := by simp [old]
    change 2*old s 0 + F*4 = 2*old s (z+atom c ((n-2)*q c)) + F*0
    rw [hz,old_add,old_atom];omega
  · have h1 : (rest q i).1 + (fun _ => 1) + (packet q i).1 = q + atom i 1 := by
      funext j
      have := hq j
      by_cases h : j = i
      · subst j; simp [rest,packet,atom,add_comm]
      simp [rest,packet,atom,h];omega
    have h2 := congrArg (old s) h1
    have h3 : old s (fun _ => 1) = ∑ i, s i := by simp [old]
    simp only [old_add,packet,old_atom,h3,hsum,hp,mul_one] at h2
    change 2*old s (atom i 1) + F*2 = 2*old s (rest q i).1 + F*0
    rw [old_atom,mul_one];omega
  · simp [total,packet,old_atom,hp]

theorem conserved (a : Base q s P F) (c : Fin n) {x y : V n}
    (w : Path (trades q c) x y) : total s F x = total s F y := by
  induction w with
  | refl => rfl
  | move z h => rw [total_add,total_add,correct a c h]
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

end Mallard
