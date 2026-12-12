import MedAnswer
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Basic
noncomputable section
namespace Med

/-- Finite formulation, with no restriction on the location of the set. -/
def FiniteMediated (B L : Set E) :=
  B ⊆ L ∧ L.Finite ∧ (∀ x ∈ L, Z x) ∧ L ⊆ B ∪ Mid L

def finiteMMS (B : Set E) := {x | ∃ L, FiniteMediated B L ∧ x ∈ L}

lemma finite_bound {B L : Set E} (f : B.Finite) (m : FiniteMediated B L) :
    L ⊆ convexHull ℝ B := by
  intro x hx
  by_contra out
  obtain ⟨g,c,l,h⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ B) (f.isClosed_convexHull ℝ) out
  obtain ⟨p,hp,hi⟩ := Set.exists_max_image L g m.2.1 ⟨x,hx⟩
  let S := {q | q ∈ L ∧ g q = g p}
  let sq := fun q : E => q.1^2 + q.2^2
  have fs : S.Finite := m.2.1.subset fun _ a => a.1
  obtain ⟨q,⟨hq,hg⟩,hm⟩ := Set.exists_max_image S sq fs ⟨p,hp,rfl⟩
  have nq : q ∉ B := fun a => by
    have b := l q (subset_convexHull ℝ B a)
    linarith [hi x hx]
  obtain ⟨a,ha,b,hb,_,_,ne,e⟩ := (m.2.2.2 hq).resolve_left nq
  have gg := congrArg g e
  rw [map_add,map_add,hg] at gg
  have ha' := hi a ha
  have hb' := hi b hb
  have i := hm a ⟨ha,by linarith⟩
  have j := hm b ⟨hb,by linarith⟩
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [Prod.fst_add,Prod.snd_add] at e1 e2
  unfold sq at i j
  have t : (a.1-b.1)^2+(a.2-b.2)^2 ≤ 0 := by
    calc
      _ = 2*(a.1^2+a.2^2)+2*(b.1^2+b.2^2)-(a.1+b.1)^2-(a.2+b.2)^2 := by ring
      _ ≤ 0 := by rw [e1,e2]; linarith
  apply ne
  apply Prod.ext <;> nlinarith [sq_nonneg (a.1-b.1), sq_nonneg (a.2-b.2)]

lemma finite_eq {B : Set E} (f : B.Finite) (b : B.Nonempty) : finiteMMS B = MMS B := by
  apply Set.Subset.antisymm
  · rintro x ⟨L,m,hx⟩
    exact ⟨L,⟨m.1,fun y hy => ⟨m.2.2.1 y hy,finite_bound f m hy⟩,m.2.2.2⟩,hx⟩
  · rintro x ⟨L,m,hx⟩
    exact ⟨L,⟨m.1,(finite_pts f b).subset m.2.1,fun _ h => (m.2.1 h).1,m.2.2⟩,hx⟩

theorem finite_planar (u v w : E) (hu : EvenPt u) (hv : EvenPt v) (hw : EvenPt w) :
    finiteMMS {u,v,w} = ({u,v,w} : Set E) ∪ Mid {u,v,w} ∨
    finiteMMS {u,v,w} = pts {u,v,w} := by
  rw [finite_eq (by simp : ({u,v,w} : Set E).Finite) (Set.insert_nonempty _ _)]
  exact planar u v w hu hv hw
#print axioms finite_planar
end Med
