import CupSpreadBounds
import CupSpreadDomain
import Mathlib.Algebra.BigOperators.Fin
import Init.Data.List.Nat.Sum

namespace CupSpread

def TargetList (p A B o : ℕ) : List ℕ :=
  List.replicate p o ++ List.replicate A (o+1) ++ List.replicate B (o-1)

def ListState (l : List ℕ) : State l.length := l.get

theorem target_length (p A B o : ℕ) : (TargetList p A B o).length=p+A+B := by
  simp [TargetList,Nat.add_assoc]

theorem target_sum (p A B o : ℕ) :
    (TargetList p A B o).sum=p*o+A*(o+1)+B*(o-1) := by
  simp [TargetList,Nat.add_assoc]

theorem total_list_state (l : List ℕ) : Total (ListState l)=l.sum := by
  have h := (List.sum_ofFn (f := fun i : Fin l.length => l.get i)).symm
  simpa only [Total,ListState,List.get_eq_getElem,List.ofFn_getElem] using h

theorem target_entry_bounds (p A B o : ℕ) (x : ℕ) (hx : x∈TargetList p A B o) :
    o-1≤x ∧ x≤o+1 := by
  simp only [TargetList,List.mem_append,List.mem_replicate] at hx
  rcases hx with (⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩ <;> omega

theorem target_state_positive (p A B o : ℕ) (ho : 2≤o) :
    Positive (ListState (TargetList p A B o)) := by
  intro i
  have hi := List.get_mem (TargetList p A B o) i
  have hb := target_entry_bounds p A B o _ hi
  dsimp only [ListState]
  omega

theorem target_state_spread (p A B o : ℕ) (ho : 1≤o) :
    SpreadBound (ListState (TargetList p A B o)) 2 := by
  intro i j
  have hi := target_entry_bounds p A B o _ (List.get_mem (TargetList p A B o) i)
  have hj := target_entry_bounds p A B o _ (List.get_mem (TargetList p A B o) j)
  dsimp only [ListState]
  omega

/-- A finite target distribution realizing the count arithmetic, with positivity and spread. -/
theorem target_state_certificate (p A B o n : ℕ) (ho : 2≤o)
    (hs : p*o+A*(o+1)+B*(o-1)=n) :
    Positive (ListState (TargetList p A B o)) ∧
    Total (ListState (TargetList p A B o))=n ∧
    SpreadBound (ListState (TargetList p A B o)) 2 := by
  refine ⟨target_state_positive p A B o ho,?_,target_state_spread p A B o (by omega)⟩
  rw [total_list_state,target_sum,hs]

end CupSpread

#print axioms CupSpread.TargetList
#print axioms CupSpread.ListState
#print axioms CupSpread.target_length
#print axioms CupSpread.target_sum
#print axioms CupSpread.total_list_state
#print axioms CupSpread.target_entry_bounds
#print axioms CupSpread.target_state_positive
#print axioms CupSpread.target_state_spread
#print axioms CupSpread.target_state_certificate
