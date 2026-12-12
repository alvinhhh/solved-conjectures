import LineTest

namespace KuhnLine.Paint
variable {n p : ℕ} (f : Paint n p) (hp : 0 < p)

def test (s : ℤ) (v : Node p) (i : Option (Fin (v.1+1))) : Bool :=
  decide (v.1 ≤ n) && testPort n (v.2.labels f) v.2.steps s i

theorem test_iff (s : ℤ) (v : Node p) (i : Option (Fin (v.1+1))) :
    f.test s v i = true ↔ (f.path hp).has s v i := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq,testPort_iff]
  exact ⟨fun ⟨h,t⟩ => ⟨Node.edge_enabled (f:=f) (v:=v) h t,t⟩,
    fun ⟨h,t⟩ => ⟨h.1,t⟩⟩

/-- Try each deleted vertex and the upward move. No search over orders
or over other simplices is needed. -/
def step (s : ℤ) (v : Node p) : Node p :=
  if h : ∃ i, f.test s v (some i) = true then
    v.2.cross hp (some (Fin.find _ h))
  else if f.test s v none then v.2.cross hp none else v

theorem step_eq (s : ℤ) : f.step hp s = (f.path hp).follow s := by
  funext v
  unfold step
  split
  · next h =>
    exact ((f.path hp).actual ((f.test_iff hp s v _).mp (Fin.find_spec h))).symm
  · next h =>
    split
    · next a => exact ((f.path hp).actual ((f.test_iff hp s v _).mp a)).symm
    · next a =>
      have bad : ¬ ∃ i, (f.path hp).has s v i := by
        rintro ⟨i,hi⟩
        have ht := (f.test_iff hp s v i).mpr hi
        cases i with
        | none => exact a ht
        | some i => exact h ⟨i,ht⟩
      rw [Diagram.follow,dite_eq_right bad]

theorem step_bound (s : ℤ) {v : Node p} (h : v.1 ≤ n) :
    (f.step hp s v).1 ≤ n := by
  rw [f.step_eq hp]
  let G := f.path hp
  by_cases a : ∃ i, G.has s v i
  · obtain ⟨i,hi⟩ := a
    rw [G.actual hi]
    exact G.bound _ (G.reciprocal v hi.1 s i hi.2).1
  rw [Diagram.follow,dite_eq_right a]
  exact h

end KuhnLine.Paint

#print axioms KuhnLine.Paint.test
#print axioms KuhnLine.Paint.test_iff
#print axioms KuhnLine.Paint.step
#print axioms KuhnLine.Paint.step_eq
#print axioms KuhnLine.Paint.step_bound
