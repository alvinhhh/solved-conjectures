import LineSwap
import LineEnds
import LineFace

/-! Neighbor rules in the nested cube. The ambient type admits all
dimensions. Only nodes of dimension at most n can be active. -/
namespace KuhnLine
abbrev Node (p : ℕ) := Σ d : ℕ, Box p d

namespace Box
variable {n d p : ℕ}

def node (b : Box p d) : Node p := ⟨d,b⟩

def side (b : Box p (d+1)) (i : Fin (d+2)) : Node p :=
  if i = 0 then
    if (b.base b.first).val + 1 < p then b.ahead.node else b.drop.node
  else if e : i.val < d+1 then
    (b.exchange ⟨i.val-1,by omega⟩ ⟨i.val,e⟩).node
  else b.back.node

def ordinary : {k : ℕ} → Box p k → Fin (k+1) → Node p
  | 0,b,_ => b.node
  | _+1,b,i => b.side i

def cross (hp : 0 < p) (b : Box p d) : Option (Fin (d+1)) → Node p
  | none => (b.rise hp).node
  | some i => b.ordinary i

variable (b : Box p (d+1)) (hp : 0 < p)

theorem cross_first (r : b.room) : b.cross hp (some 0) = b.ahead.node := by
  unfold room at r
  rw [cross,ordinary,side,ite_eq_left rfl,ite_eq_left r]

theorem cross_blocked (r : ¬b.room) : b.cross hp (some 0) = b.drop.node := by
  unfold room at r
  rw [cross,ordinary,side,ite_eq_left rfl,ite_eq_right r]

theorem cross_end : b.cross hp (some (Fin.last (d+1))) = b.back.node := by
  rw [cross,ordinary,side,ite_eq_right (by simp),dite_eq_right (by simp)]

theorem cross_inside {i : Fin (d+2)} (ne : i ≠ 0) {x y : Fin (d+1)}
    (hx : x.val+1 = i.val) (hy : y.val = i.val) :
    b.cross hp (some i) = (b.exchange x y).node := by
  have hi : i.val < d + 1 := hy ▸ y.isLt
  rw [cross,ordinary,side,ite_eq_right ne,dite_eq_left hi]
  have a : (⟨i.val-1,by omega⟩ : Fin (d+1)) = x := Fin.ext (by simp only; omega)
  have c : (⟨i.val,hi⟩ : Fin (d+1)) = y := Fin.ext hy.symm
  rw [a,c]

end Box

namespace Node
variable {n p : ℕ}

def enabled (f : Paint n p) (v : Node p) : Prop :=
  v.1 ≤ n ∧ ∃ h P, Port (v.2.labels f) h P

def edge (f : Paint n p) (v : Node p) (s : ℤ) :=
  Incident n (v.2.labels f) v.2.steps s

def reverseEdge (f : Paint n p) (hp : 0 < p) (v w : Node p) (s : ℤ) : Prop :=
  w.1 ≤ n ∧ ∃ j, edge f w (-s) j ∧ w.2.cross hp j = v

theorem edge_enabled {f : Paint n p} {v : Node p} (h : v.1 ≤ n)
    {s : ℤ} {i} (e : edge f v s i) : enabled f v := by
  refine ⟨h,?_⟩
  cases i with
  | some k =>
    obtain ⟨_,P,p',_⟩ := e
    exact ⟨k,P,p'⟩
  | none =>
    obtain ⟨_,P,a,_⟩ := e
    have full : Complete (v.2.labels f) := by
      rw [Complete,← funext a]
      exact P.bijective
    exact (complete_port full).exists

end Node
end KuhnLine

#print axioms KuhnLine.Node
#print axioms KuhnLine.Box.node
#print axioms KuhnLine.Box.side
#print axioms KuhnLine.Box.ordinary
#print axioms KuhnLine.Box.cross
#print axioms KuhnLine.Box.cross_first
#print axioms KuhnLine.Box.cross_blocked
#print axioms KuhnLine.Box.cross_end
#print axioms KuhnLine.Box.cross_inside
#print axioms KuhnLine.Node.enabled
#print axioms KuhnLine.Node.edge
#print axioms KuhnLine.Node.reverseEdge
#print axioms KuhnLine.Node.edge_enabled
