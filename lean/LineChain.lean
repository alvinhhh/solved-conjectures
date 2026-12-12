import LinePath
import Mathlib.Data.Fin.Tuple.Basic

namespace KuhnLine
variable {p n d : ℕ}

def pick (L : Colors d) : Fin (d+1) :=
  if h : ∃ i, L i = Fin.last d then Fin.find _ h else 0

theorem pick_color {L : Colors d} (c : Complete L) : L (pick L) = Fin.last d := by
  have h := c.2 (Fin.last d)
  rw [pick,dite_eq_left h]
  exact Fin.find_spec h

def Paint.read (f : Paint n p) (v : Node p) : Point n p :=
  v.2.vertex n (pick (v.2.labels f))

namespace Box
variable (b : Box p n)

theorem full_coord (i : Fin (n+1)) (j : Fin n) :
    (b.vertex n i j).val =
      (b.base j).val + if (b.steps.symm j).val < i.val then 1 else 0 := by
  have e := b.free i j (le_refl n)
  change b.vertex n i j = b.pos i j at e
  exact congrArg Fin.val e

theorem ordered (i j : Fin (n+1)) (h : i.val ≤ j.val) (k : Fin n) :
    (b.vertex n i k).val ≤ (b.vertex n j k).val := by
  rw [b.full_coord,b.full_coord]
  split <;> split <;> omega

theorem chain (i : Fin n) (k : Fin n) :
    (b.vertex n (Fin.ofNat _ i.val) k).val ≤ (b.vertex n (Fin.ofNat _ (i.val+1)) k).val ∧
    (b.vertex n (Fin.last n) k).val ≤ (b.vertex n 0 k).val + 1 := by
  constructor
  · apply b.ordered
    change i.val % (n+1) ≤ (i.val+1) % (n+1)
    rw [Nat.mod_eq_of_lt (by omega : i.val < n+1),
      Nat.mod_eq_of_lt (by omega : i.val+1 < n+1)]
    omega
  rw [b.full_coord,b.full_coord]
  split <;> split <;> omega

theorem distinct (f : Paint n p) (u : Complete (b.labels f)) :
    Function.Injective (b.vertex n) := by
  intro i j e
  exact u.1 (Fin.ext (congrArg f.color e))

end Box

/-- The solution condition allows the first composition to fail anywhere.
The second failure is accepted only off the source. -/
def Answer {V : Type*} (P S : V → V) (z v : V) : Prop :=
  P (S v) ≠ v ∨ v ≠ z ∧ S (P v) ≠ v

theorem Paint.top_cell (f : Paint n p) (hp : 0 < p) (hn : 0 < n) {v : Node p}
    (a : Answer ((f.path hp).follow 1) ((f.path hp).follow (-1)) (f.path hp).origin v) :
    ∃ b : Box p n, v = b.node ∧ Complete (b.labels f) := by
  let G := f.path hp
  have off : v ≠ G.origin := by
    rintro rfl
    exact a.elim (fun h => h (G.start hn).2.2) (fun h => h.1 rfl)
  obtain ⟨_,e,u⟩ := G.decode v off (a.imp_right And.right)
  obtain ⟨d,b⟩ := v
  change d = n at e
  subst d
  exact ⟨b,rfl,u⟩

end KuhnLine

#print axioms KuhnLine.pick
#print axioms KuhnLine.pick_color
#print axioms KuhnLine.Paint.read
#print axioms KuhnLine.Box.full_coord
#print axioms KuhnLine.Box.ordered
#print axioms KuhnLine.Box.chain
#print axioms KuhnLine.Box.distinct
#print axioms KuhnLine.Answer
#print axioms KuhnLine.Paint.top_cell
