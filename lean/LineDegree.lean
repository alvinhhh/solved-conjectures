import LineIncidence

/-! Local degrees for the nested oriented complex. No fictitious
deletion is counted at the all-upper corner. -/
namespace KuhnLine
variable {d n : ℕ} {L : Colors d} {π : Order d}

/-- None denotes the upward port and some h omits vertex h. -/
def Incident (n : ℕ) (L : Colors d) (π : Order d) (s : ℤ) :
    Option (Fin (d+1)) → Prop
  | none => d < n ∧ ∃ P : Order (d+1), (∀ i, P i = L i) ∧ -direction π P = s
  | some h => 0 < d ∧ ∃ P, Port L h P ∧ direction π P = s

theorem Port.agree {h : Fin (d+1)} {P : Order (d+1)}
    (p : Port L h P) (b : Complete L) : ∀ i, P i = L i := by
  intro i
  rw [p i]
  split
  · next e => rw [e, p.full.mp b]
  · rfl

theorem disjoint_sign (π : Order d) (P : Order (d+1)) :
    -direction π P ≠ direction π P := by
  rcases unit_direction π P with e|e <;> rw [e] <;> decide

theorem Incident.unique {i j : Option (Fin (d+1))} {s : ℤ}
    (a : Incident n L π s i) (b : Incident n L π s j) : i = j := by
  have mixed (k : Fin (d+1)) (u : Incident n L π s none)
      (v : Incident n L π s (some k)) : False := by
    obtain ⟨_,P,e,f⟩ := u
    obtain ⟨_,Q,p,g⟩ := v
    have full : Complete L := by
      rw [Complete, ← funext e]
      exact P.bijective
    have pq : P = Q := by
      ext t : 1
      exact (e t).trans (p.agree full t).symm
    subst Q
    exact disjoint_sign π P (f.trans g.symm)
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some k => exact (mixed k a b).elim
  | some h =>
    cases j with
    | none => exact (mixed h b a).elim
    | some k =>
      obtain ⟨_,P,p,f⟩ := a
      obtain ⟨_,Q,q,g⟩ := b
      by_cases eq : h = k
      · rw [eq]
      exact (disjoint_sign π P ((p.opposite q eq π).symm.trans (g.trans f.symm))).elim

/-- A nonterminal positive-dimensional node has both signs. -/
theorem balanced (hd : 0 < d) (h : d ≤ n) (π : Order d)
    (valid : ∃ i P, Port L i P) (internal : ¬(d = n ∧ Complete L)) :
    (∃! i, Incident n L π 1 i) ∧ (∃! i, Incident n L π (-1) i) := by
  obtain ⟨i,P,p⟩ := valid
  have pos : ∃! j, Incident n L π (direction π P) j := by
    have a : Incident n L π (direction π P) (some i) := ⟨hd,P,p,rfl⟩
    exact ⟨_,a,fun _ b => b.unique a⟩
  have neg : ∃! j, Incident n L π (-direction π P) j := by
    by_cases full : Complete L
    · have lt : d < n := lt_of_le_of_ne h (fun e => internal ⟨e,full⟩)
      have a : Incident n L π (-direction π P) none := ⟨lt,P,p.agree full,rfl⟩
      exact ⟨_,a,fun _ b => b.unique a⟩
    obtain ⟨k,⟨ne,Q,q⟩,_⟩ := p.classify full
    have a : Incident n L π (-direction π P) (some k) := ⟨hd,Q,q,p.opposite q ne π⟩
    exact ⟨_,a,fun _ b => b.unique a⟩
  rcases unit_direction π P with e|e <;> rw [e] at pos neg
  · exact ⟨pos,neg⟩
  rw [neg_neg] at neg
  exact ⟨neg,pos⟩

theorem corner (hn : 0 < n) (L : Colors 0) (π : Order 0)
    (s : ℤ) (i : Option (Fin 1)) :
    Incident n L π s i ↔ i = none ∧ s = -1 := by
  cases i with
  | some h => simp [Incident]
  | none =>
    constructor
    · rintro ⟨_,P,_,e⟩
      exact ⟨rfl,e.symm.trans (source π P)⟩
    · rintro ⟨_,rfl⟩
      exact ⟨hn,1,fun _ => @Subsingleton.elim (Fin 1) (by infer_instance) _ _,source π 1⟩

theorem terminal (hd : 0 < d) (π : Order d) (full : Complete L) :
    ∃! i, ∃ s, Incident d L π s i := by
  obtain ⟨h,⟨P,p⟩,u⟩ := complete_port full
  refine ⟨some h,⟨direction π P,hd,P,p,rfl⟩,?_⟩
  rintro (_|k) ⟨s,a⟩
  · exact (lt_irrefl d a.1).elim
  obtain ⟨_,Q,q,_⟩ := a
  rw [u k ⟨Q,q⟩]

end KuhnLine

#print axioms KuhnLine.Incident
#print axioms KuhnLine.Port.agree
#print axioms KuhnLine.disjoint_sign
#print axioms KuhnLine.Incident.unique
#print axioms KuhnLine.balanced
#print axioms KuhnLine.corner
#print axioms KuhnLine.terminal
