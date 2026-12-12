import NestedGame

/-! Pair comparisons force both remote service obligations and rule out a distant terminal pair. -/
noncomputable section
namespace ReplacementPF.Nested
open Finset
open scoped Classical

variable {X Y I : Type} {L R j q D t m : ℕ}


variable [Fintype I] {r : ℕ} {Q : Finset X} {A : Finset (I × Bool)} {C : Finset (Site X I)}
    {d : Metric X} {f : Metric (Site X I)}

structure Scale (d : Metric X) (f : Metric (Site X I)) (r R L : ℕ) : Prop where
  eq : f.d = dist d R L
  low : r < R
  far : R*R ≤ L

variable (a : Scale d f r R L)
include a

omit [Fintype I] in
theorem Scale.bounds : R ≤ L ∧ r*R < L := by
  have := a.low
  exact ⟨(Nat.le_mul_of_pos_left R (by omega : 0 < R)).trans a.far,
    (Nat.mul_lt_mul_of_pos_right a.low (by omega : 0 < R)).trans_le a.far⟩

omit [Fintype I] in
theorem Scale.region (p : I × Bool) (b : Bool) (c : Site X I)
    (h : f.d (.inr (p,b)) c < L) : side c = some p ∨ side c = some (twin p) := by
  rw [a.eq] at h
  rcases c with x|⟨⟨i,g⟩,t⟩
  · exact (lt_irrefl _ h).elim
  have eq : p.1 = i := by
    by_contra n
    simp [dist,remoteDist,n] at h
  subst i
  rcases p with ⟨p,z⟩
  cases z <;> cases g <;> simp [side,twin]

omit [Fintype I] in
theorem Scale.single (p : I × Bool) (b : Bool) (c : Site X I)
    (h : f.d (.inr (p,b)) c < R) : side c = some p := by
  rw [a.eq] at h
  have := a.bounds.1
  rcases c with x|⟨z,t⟩
  · exact (not_lt_of_ge this h).elim
  by_cases e : p = z
  · subst z; rfl
  simp only [dist,remoteDist,ite_eq_right e] at h
  split at h <;> omega

theorem Scale.served (test : PairTest f r (population Q A) C) : A ⊆ used C := by
  intro p hp
  obtain ⟨c,hc,h⟩ := test (.inr (p,false)) (in_remote.mpr (Or.inl rfl))
    (.inr (p,true)) (in_remote.mpr (Or.inr hp)) (by simp)
  have eq : f.d (.inr (p,false)) (.inr (p,true)) = 1 := by simp [a.eq,dist,remoteDist]
  rw [eq,mul_one] at h
  apply (project C p).mpr
  exact ⟨c,hc,h.elim (fun t => a.single p false c (t.trans_lt a.low))
    (fun t => a.single p true c (t.trans_lt a.low))⟩

theorem Scale.covered (test : PairTest f r (population Q A) C) (p : I × Bool) :
    p ∈ used C ∨ twin p ∈ used C := by
  have ne : p ≠ twin p := by rcases p with ⟨i,b⟩; cases b <;> simp [twin]
  obtain ⟨c,hc,h⟩ := test (.inr (p,false)) (in_remote.mpr (Or.inl rfl))
    (.inr (twin p,false)) (in_remote.mpr (Or.inl rfl)) (by simp [ne])
  have eq : f.d (.inr (p,false)) (.inr (twin p,false)) = R := by
    simp only [a.eq,dist,remoteDist,ite_eq_right ne]
    exact ite_eq_left rfl
  rw [eq] at h
  have res : side c = some p ∨ side c = some (twin p) := by
    rcases h with l|l
    · exact a.region p false c (l.trans_lt a.bounds.2)
    have w := a.region (twin p) false c (l.trans_lt a.bounds.2)
    rwa [show twin (twin p) = p by simp [twin], or_comm] at w
  exact res.imp (fun t => (project C p).mpr ⟨c,hc,t⟩)
    (fun t => (project C _).mpr ⟨c,hc,t⟩)

variable [Fintype X]

omit [Fintype I] in
theorem Scale.too_far {u : X} (far : ∀ c ∈ targetsIn C, R ≤ d.d c u)
    (c : Site X I) (hc : c ∈ C) : r * R < f.d (.inl u) c := by
  rw [a.eq]
  rcases c with x|y
  · have l := far x (mem_filter.mpr ⟨mem_univ _,hc⟩)
    change r * R < R * d.d u x
    rw [d.sym,mul_comm r]
    exact Nat.mul_lt_mul_of_pos_left (a.low.trans_le l) ((Nat.zero_le r).trans_lt a.low)
  exact a.bounds.2

theorem Scale.terminal {u v : X} (test : PairTest f r (population {u,v} A) C)
    (ne : u ≠ v) (one : d.d u v = 1) (far : ∀ c ∈ targetsIn C, R ≤ d.d c u ∧ R ≤ d.d c v) :
    False := by
  obtain ⟨c,hc,h⟩ := test (.inl u) (in_target.mpr (by simp)) (.inl v) (in_target.mpr (by simp))
    (by simp [ne])
  rw [show f.d (.inl u) (.inl v) = R by simp [a.eq,dist,one]] at h
  exact h.elim (a.too_far (fun x hx => (far x hx).1) c hc).not_ge
    (a.too_far (fun x hx => (far x hx).2) c hc).not_ge

end ReplacementPF.Nested

#print axioms ReplacementPF.Nested.Scale
#print axioms ReplacementPF.Nested.Scale.bounds
#print axioms ReplacementPF.Nested.Scale.region
#print axioms ReplacementPF.Nested.Scale.single
#print axioms ReplacementPF.Nested.Scale.served
#print axioms ReplacementPF.Nested.Scale.covered
#print axioms ReplacementPF.Nested.Scale.too_far
#print axioms ReplacementPF.Nested.Scale.terminal
