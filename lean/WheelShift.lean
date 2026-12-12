import TraceLeast
import Mathlib.Data.Nat.Find

/-! A phase may start anywhere on a periodic sequence. Agreement with
a shifted tail transports every finite block and every positive period. -/
namespace RationalPower.Wheels
open Circuits

variable {α : Type*} {X Y : ℕ → α} {p q : ℕ}

def Repeats (X : ℕ → α) (p : ℕ) := ∀ i, X (i+p) = X i

structure Least (X : ℕ → α) (p : ℕ) : Prop where
  pos : 0 < p
  per : Repeats X p
  least : ∀ q, 0 < q → Repeats X q → p ≤ q

def Apart (X Y : ℕ → α) := ∀ a b : ℕ, ∃ t, X (a+t) ≠ Y (b+t)

theorem Apart.rev (h : Apart X Y) : Apart Y X := by
  intro b a
  obtain ⟨t,ht⟩ := h a b
  exact ⟨t,ht.symm⟩

theorem Repeats.many (h : Repeats X p) (i d : ℕ) : X (i+d*p) = X i := by
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.succ_mul,← Nat.add_assoc,h _]; exact ih

theorem Repeats.rem (h : Repeats X p) (_hp : 0 < p) (i : ℕ) : X i = X (i%p) := by
  have aux := h.many (i%p) (i/p)
  rw [Nat.mul_comm (i/p),Nat.mod_add_div] at aux
  exact aux

theorem Repeats.reduce (h : Repeats X p) (hp : 0 < p) (i : ℕ) :
    ∀ t, X (i+t) = X (i%p+t) := by
  intro t
  rw [h.rem hp (i+t),h.rem hp (i%p+t),Nat.mod_add_mod]

theorem Least.forward (h : Least X p) {a b : ℕ} (same : ∀ t, X (a+t) = Y (b+t)) (s : ℕ) :
    ∃ i, ∀ t, X (s+t) = Y (i+t) := by
  have le : a ≤ a*p := Nat.le_mul_of_pos_right _ h.pos
  refine ⟨b+(s+a*p-a),fun t => ?_⟩
  rw [Nat.add_assoc b,← same,show a+(s+a*p-a+t) = s+t+a*p by omega,h.per.many]

theorem Least.compare (hy : Least Y q) {a b : ℕ}
    (same : ∀ t, X (a+t) = Y (b+t)) (hp : 0 < p) (per : Repeats X p) :
    q ≤ p := by
  obtain ⟨i,hi⟩ := hy.forward (fun t => (same t).symm) 0
  apply hy.least _ hp
  intro j
  simp only [Nat.zero_add] at hi
  rw [hi (j+p),hi j,← Nat.add_assoc,per _]

theorem Least.shift (h : Least X p) (a : ℕ) : Least (fun i => X (a+i)) p := by
  refine ⟨h.pos,fun i => ?_,fun q hq hrep => h.compare (a:=0) (b:=a)
    (X:=fun i => X (a+i)) (fun i => by simp) hq hrep⟩
  rw [← Nat.add_assoc,h.per _]

theorem Least.primitive (h : Least X p) : Primitive X p := by
  apply primitive_of_least X p h.pos h.per
  intro r hr lt
  by_contra! he
  exact lt.not_ge (h.least r hr he)

theorem Least.separated (h : Least X p) {i j : ℕ} (lt : i < j) (close : j < i+p) :
    block X i p ≠ block X j p := by
  have h0 := (h.shift i).primitive.2.2 0 (j-i) h.pos (by omega) (by omega)
  intro he
  apply h0
  apply (block_agree _ _ _ _ _).2
  intro d hd
  simpa only [Nat.zero_add,← Nat.add_assoc,Nat.add_sub_of_le lt.le] using
    (block_agree _ _ _ _ _).1 he d hd

end RationalPower.Wheels

#print axioms RationalPower.Wheels.Repeats
#print axioms RationalPower.Wheels.Least
#print axioms RationalPower.Wheels.Apart
#print axioms RationalPower.Wheels.Apart.rev
#print axioms RationalPower.Wheels.Repeats.many
#print axioms RationalPower.Wheels.Repeats.rem
#print axioms RationalPower.Wheels.Repeats.reduce
#print axioms RationalPower.Wheels.Least.forward
#print axioms RationalPower.Wheels.Least.compare
#print axioms RationalPower.Wheels.Least.shift
#print axioms RationalPower.Wheels.Least.primitive
#print axioms RationalPower.Wheels.Least.separated
