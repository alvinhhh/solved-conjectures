import LineBits

/-! Evaluate each vertex color once. Reuse the vector of labels for
every omission and for both directions. -/
namespace KuhnLine.Code

def table {A : Type} {k : ℕ} (r : Fin k → A) : Fin k → A :=
  let a := Vector.ofFn r
  fun i => a[i.val]

theorem table_eq {A : Type} {k : ℕ} (r : Fin k → A) : table r = r := by
  funext i
  simp [table]

variable {p n : ℕ} (f : Paint n p) (hp : 0 < p)

def scan (n : ℕ) (hp : 0 < p) {d : ℕ} (b : Box p d) (L : Colors d) (s : ℤ) : Node p :=
  let ok := fun i => decide (d ≤ n) && testPort n L b.steps s i
  if h : ∃ i, ok (some i) = true then b.cross hp (some (Fin.find _ h))
  else if ok none then b.cross hp none else b.node

def both (w : Word n p) : Word n p × Word n p :=
  let v := parse hp w
  if valid hp w then
    let L := table (v.2.labels f)
    (emit n (scan (n:=n) hp v.2 L 1),emit n (scan (n:=n) hp v.2 L (-1)))
  else (w,w)

theorem both_eq (w : Word n p) : both f hp w =
    (neighbor f hp 1 w,neighbor f hp (-1) w) := by
  simp only [both,table_eq,neighbor]
  split <;> rfl

end KuhnLine.Code

#print axioms KuhnLine.Code.table
#print axioms KuhnLine.Code.table_eq
#print axioms KuhnLine.Code.scan
#print axioms KuhnLine.Code.both
#print axioms KuhnLine.Code.both_eq
