import LineDiagram

namespace KuhnLine
variable {V : Type*} {n : ℕ}

/-- One of the two possible composition failures always exists off the
source. Finiteness alone suffices. This is not a running time bound. -/
theorem finite_line [Finite V] (P S : V → V) (v₀ : V) (hp : P v₀ = v₀)
    (hs : S v₀ ≠ v₀) (hps : P (S v₀) = v₀) :
    ∃ v, v ≠ v₀ ∧ P (S v) ≠ v := by
  by_contra bad
  have left : Function.LeftInverse P S := by
    intro v
    by_cases h : v = v₀
    · rw [h,hps]
    exact Classical.byContradiction (fun he => bad ⟨v,h,he⟩)
  obtain ⟨a,e⟩ := Finite.surjective_of_injective left.injective v₀
  have h : a = v₀ := (left a).symm.trans ((congrArg P e).trans hp)
  exact hs ((congrArg S h.symm).trans e)

theorem Diagram.exists_complete [Finite V] (G : Diagram V n) (hn : 0 < n) :
    ∃ v, G.active v ∧ G.dim v = n ∧ Complete (G.colors v) := by
  obtain ⟨hp,hs,hps⟩ := G.start hn
  obtain ⟨v,ne,e⟩ := finite_line (G.follow 1) (G.follow (-1)) G.origin hp hs hps
  exact ⟨v,G.decode v ne (Or.inl e)⟩

end KuhnLine

#print axioms KuhnLine.finite_line
#print axioms KuhnLine.Diagram.exists_complete
