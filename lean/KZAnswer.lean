import KZMatches
import KZRational

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CyclicGrowth


/-- For the finite cyclic group of order q and right side 1, some vertex of the
minimal-function polytope has least common denominator at least 2^(n+2). -/
theorem finite_growth (q n : ℕ) (hq : 72*(n+4) ≤ q) :
    ∃ g ∈ (poly q).extremePoints ℝ, ∃ D : ℕ, IsLeast {d | Clears d g} D ∧ 2^(n+2) ≤ D := by
  classical
  let : NeZero q := ⟨by omega⟩
  obtain ⟨f,hf,hx,hy⟩ := trial hq
  let p (i r : ℕ) : ZMod q := left n i r
  have hg : 0 < gap (fun i r => f (p i r)) 0 := by
    unfold gap step
    dsimp only [p]
    rw [hx 1 (by omega) 1 (by decide),hx 1 (by omega) 0 (by decide),
      hx 0 (by omega) 1 (by decide),hx 0 (by omega) 0 (by decide)]
    norm_num [input,cost,coeff]
    linarith only [scale_pos n]
  obtain ⟨g,hv,hm,hg'⟩ := vertex_gap hf p hg
  have ht := matches_ties (matches_of_retains hx hy hm)
  have hD := clears_vertex hv
  have hd := Nat.find_spec hD
  refine ⟨g,hv,Nat.find hD,⟨hd,fun b hb => Nat.find_min' hD hb⟩,?_⟩
  exact denominator ht (fun i r => hv.1.1 (p i r)) hg' hd.1 (fun i r => hd.2 (p i r))

end CyclicGrowth

#print axioms CyclicGrowth.finite_growth
