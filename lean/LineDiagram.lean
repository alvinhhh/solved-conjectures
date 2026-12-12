import LineDegree

/-! End-of-Line soundness given geometric adjacency. Strings which do
not encode nodes are allowed in the ambient type. -/
namespace KuhnLine

structure Diagram (V : Type*) (n : ℕ) where
  origin : V
  active : V → Prop
  dim : V → ℕ
  colors : ∀ v, Colors (dim v)
  steps : ∀ v, Order (dim v)
  cross : ∀ v, Option (Fin (dim v+1)) → V
  base : active origin
  zero : ∀ v, active v → (dim v = 0 ↔ v = origin)
  bound : ∀ v, active v → dim v ≤ n
  valid : ∀ v, active v → 0 < dim v → ∃ h P, Port (colors v) h P
  leaves : cross origin none ≠ origin
  reciprocal : ∀ v, active v → ∀ s i, Incident n (colors v) (steps v) s i →
    active (cross v i) ∧ ∃ j, Incident n (colors (cross v i)) (steps (cross v i)) (-s) j ∧
      cross (cross v i) j = v

namespace Diagram
variable {V : Type*} {n : ℕ} (G : Diagram V n)

def has (s : ℤ) (v : V) (i : Option (Fin (G.dim v+1))) : Prop :=
  G.active v ∧ Incident n (G.colors v) (G.steps v) s i

noncomputable def follow (s : ℤ) (v : V) : V := by
  classical
  exact if h : ∃ i, G.has s v i then G.cross v h.choose else v

theorem actual {s : ℤ} {v : V} {i} (p : G.has s v i) : G.follow s v = G.cross v i := by
  have h : ∃ i, G.has s v i := ⟨i,p⟩
  rw [follow,dite_eq_left h,h.choose_spec.2.unique p.2]

theorem back {s : ℤ} {v : V} {i} (p : G.has s v i) :
    G.follow (-s) (G.follow s v) = v := by
  obtain ⟨a,j,b,e⟩ := G.reciprocal v p.1 s i p.2
  rw [G.actual p,G.actual (s := -s) (v := G.cross v i) (i := j) ⟨a,b⟩,e]

theorem at_origin (hn : 0 < n) (s : ℤ) (i : Option (Fin (G.dim G.origin+1))) :
    G.has s G.origin i ↔ i = none ∧ s = -1 := by
  have aux {d : ℕ} (z : d = 0) (L : Colors d) (π : Order d) (k : Option (Fin (d+1))) :
      Incident n L π s k ↔ k = none ∧ s = -1 := by
    subst d
    exact corner hn L π s k
  rw [has,and_iff_right G.base,aux ((G.zero _ G.base).mpr rfl)]

theorem start (hn : 0 < n) :
    G.follow 1 G.origin = G.origin ∧ G.follow (-1) G.origin ≠ G.origin ∧
    G.follow 1 (G.follow (-1) G.origin) = G.origin := by
  have p := (G.at_origin hn (-1) none).mpr ⟨rfl,rfl⟩
  have no : ¬∃ i, G.has 1 G.origin i := by
    rintro ⟨i,h⟩
    exact (by decide : (1:ℤ) ≠ -1) ((G.at_origin hn 1 i).mp h).2
  exact ⟨by rw [follow,dite_eq_right no], by rw [G.actual p]; exact G.leaves,
    by simpa only [neg_neg] using G.back p⟩

/-- Any inconsistent composition off the source gives a complete top cell. -/
theorem decode (v : V) (ne : v ≠ G.origin)
    (ans : G.follow 1 (G.follow (-1) v) ≠ v ∨ G.follow (-1) (G.follow 1 v) ≠ v) :
    G.active v ∧ G.dim v = n ∧ Complete (G.colors v) := by
  have a : G.active v := by
    by_contra bad
    have e (s : ℤ) : G.follow s v = v := by
      have no : ¬∃ i, G.has s v i := by
        rintro ⟨_,h⟩
        exact bad h.1
      rw [follow,dite_eq_right no]
    simp only [e,ne_eq,not_true_eq_false,or_self] at ans
  refine ⟨a,?_⟩
  by_contra inner
  have hd := Nat.pos_of_ne_zero (mt (G.zero v a).mp ne)
  obtain ⟨⟨i,p,_⟩,⟨j,q,_⟩⟩ := balanced hd (G.bound v a) (G.steps v) (G.valid v a hd) inner
  rcases ans with l|r
  · apply l
    simpa only [neg_neg] using G.back (s := -1) (v := v) (i := j) ⟨a,q⟩
  exact r (G.back (s := 1) (v := v) (i := i) ⟨a,p⟩)

end Diagram
end KuhnLine

#print axioms KuhnLine.Diagram
#print axioms KuhnLine.Diagram.has
#print axioms KuhnLine.Diagram.follow
#print axioms KuhnLine.Diagram.actual
#print axioms KuhnLine.Diagram.back
#print axioms KuhnLine.Diagram.at_origin
#print axioms KuhnLine.Diagram.start
#print axioms KuhnLine.Diagram.decode
