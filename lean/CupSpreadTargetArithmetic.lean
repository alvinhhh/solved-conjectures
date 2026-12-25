import CupSpreadTargets

namespace CupSpread

theorem natural_adjacent_counts (n k p o : ℕ) (ho : 1≤o)
    (hlo : -((k:ℤ)-p)≤(n:ℤ)-(k:ℤ)*o)
    (hhi : (n:ℤ)-(k:ℤ)*o≤(k:ℤ)-p)
    (hpar : ((n:ℤ)-(k:ℤ)*o+k-p)%2=0) :
    ∃ A B : ℕ, p+A+B=k ∧ p*o+A*(o+1)+B*(o-1)=n := by
  rcases adjacent_target_counts n k p o hlo hhi hpar with ⟨A,B,hA,hB,hsum,htotal⟩
  have hAc : (A.toNat:ℤ)=A := Int.toNat_of_nonneg hA
  have hBc : (B.toNat:ℤ)=B := Int.toNat_of_nonneg hB
  have hosub : ((o-1:ℕ):ℤ)=(o:ℤ)-1 := by omega
  refine ⟨A.toNat,B.toNat,?_,?_⟩
  · omega
  · apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    rw [hAc,hBc,hosub]
    exact htotal

/-- The integer arithmetic produces a concrete finite positive target of the required total. -/
theorem exists_adjacent_target (n k p o : ℕ) (ho : 2≤o)
    (hlo : -((k:ℤ)-p)≤(n:ℤ)-(k:ℤ)*o)
    (hhi : (n:ℤ)-(k:ℤ)*o≤(k:ℤ)-p)
    (hpar : ((n:ℤ)-(k:ℤ)*o+k-p)%2=0) :
    ∃ l : List ℕ, l.length=k ∧ Positive (ListState l) ∧
      Total (ListState l)=n ∧ SpreadBound (ListState l) 2 := by
  rcases natural_adjacent_counts n k p o (by omega) hlo hhi hpar with ⟨A,B,hlen,hsum⟩
  refine ⟨TargetList p A B o,?_,target_state_certificate p A B o n ho hsum⟩
  rw [target_length,hlen]

end CupSpread

#print axioms CupSpread.natural_adjacent_counts
#print axioms CupSpread.exists_adjacent_target
