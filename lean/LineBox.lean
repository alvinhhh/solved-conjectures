import LineDiagram
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma

/-! Coordinates and labels on the nested upper faces of a cubical grid. -/
namespace KuhnLine

abbrev Point (n p : ℕ) := Fin n → Fin (p+1)

structure Paint (n p : ℕ) where
  color : Point n p → ℕ
  bound : ∀ v, color v ≤ n
  low : ∀ v j, (v j).val = 0 → color v ≠ j.val
  high : ∀ v j, (v j).val = p → color v ≤ j.val

structure Box (p d : ℕ) where
  base : Fin d → Fin p
  steps : Order d

namespace Box
variable {p d n : ℕ} (b : Box p d)

instance : Finite (Box p d) :=
  Finite.of_injective (fun b => (b.base,b.steps)) (by
    rintro ⟨u,π⟩ ⟨v,σ⟩ e
    simp only [Prod.mk.injEq] at e
    rw [e.1,e.2])

def start (p : ℕ) : Box p 0 := ⟨Fin.elim0,1⟩

theorem unique_start (b : Box p 0) : b = start p := by
  cases b with
  | mk a π =>
    have ea : a = Fin.elim0 := funext (fun i => Fin.elim0 i)
    rw [ea,Subsingleton.elim π 1]
    rfl

def pos (i : Fin (d+1)) (j : Fin d) : Fin (p+1) :=
  ⟨(b.base j).val + if (b.steps.symm j).val < i.val then 1 else 0, by
    have := (b.base j).isLt
    split <;> omega⟩

def vertex (n : ℕ) (i : Fin (d+1)) : Point n p :=
  fun j => if h : j.val < d then b.pos i ⟨j.val,h⟩ else Fin.last p

theorem free (i : Fin (d+1)) (j : Fin d) (le : d ≤ n) :
    b.vertex n i (j.castLE le) = b.pos i j := by
  simp [vertex,j.isLt]

theorem fixed (i : Fin (d+1)) (j : Fin n) (le : d ≤ j.val) :
    b.vertex n i j = Fin.last p := by
  simp [vertex, Nat.not_lt.mpr le]

theorem label_bound (f : Paint n p) (i : Fin (d+1)) :
    f.color (b.vertex n i) ≤ d := by
  by_cases h : d < n
  · apply f.high _ ⟨d,h⟩
    rw [b.fixed i _ (le_refl d)]
    rfl
  exact (f.bound _).trans (Nat.le_of_not_gt h)

def labels (f : Paint n p) : Colors d :=
  fun i => ⟨f.color (b.vertex n i),Nat.lt_succ_of_le (b.label_bound f i)⟩

theorem port_color {L : Colors d} {h : Fin (d+1)} {P : Order (d+1)}
    (u : Port L h P) (j : Fin d) : ∃ i, i ≠ h ∧ L i = j.castSucc := by
  obtain ⟨i,e⟩ := P.surjective j.castSucc
  have ne : i ≠ h := by
    rintro rfl
    exact Fin.castSucc_ne_last j (e.symm.trans u.at_hole)
  exact ⟨i,ne,by rw [← e,u i,ite_eq_right ne]⟩

end Box
end KuhnLine

#print axioms KuhnLine.Point
#print axioms KuhnLine.Paint
#print axioms KuhnLine.Box
#print axioms KuhnLine.Box.start
#print axioms KuhnLine.Box.unique_start
#print axioms KuhnLine.Box.pos
#print axioms KuhnLine.Box.vertex
#print axioms KuhnLine.Box.free
#print axioms KuhnLine.Box.fixed
#print axioms KuhnLine.Box.label_bound
#print axioms KuhnLine.Box.labels
#print axioms KuhnLine.Box.port_color
