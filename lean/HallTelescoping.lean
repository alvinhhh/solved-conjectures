import HallIncrements

/-! Recover every increment from the two endpoints. Summing along a path
recovers the value at its tip. -/

namespace HallShift.Tree

variable {P : Type} [AddCommGroup P] {n p : ℕ} [NeZero p]
    (K : Fin n → AddSubgroup P)

def extract (b : Word n p → P) (h : Respects K b) : Increments p K :=
  fun i s => ⟨b (node i s) - b (trim i.val (node i s)),h i _ _ (by
    intro j hj
    exact (ite_eq_left (show j.val < i.val from hj)).symm)⟩

theorem adjacent (b : Word n p → P) (h : Respects K b) (x : Word n p) (i : Fin n) :
    term K (extract K b h) i x = b (trim (i.val+1) x) - b (trim i.val x) := by
  by_cases nz : x i ≠ 0
  · rw [term,dite_eq_left nz]
    change b (node i (low i x,⟨x i,nz⟩)) - b (trim i.val (node i (low i x,⟨x i,nz⟩))) = _
    rw [node_edges i x nz,trimmed]
  · rw [term,dite_eq_right nz,trim_zero x i (not_not.mp nz),sub_self]

theorem restore (b : Word n p → P) (h : Respects K b) :
    label K (b 0) (extract K b h) = b := by
  funext x
  have zero : trim 0 x = 0 := by ext j; simp [trim]
  have full : trim n x = x := by funext j; simp [trim,j.isLt]
  have tel := Finset.sum_range_sub (fun i => b (trim i x)) n
  rw [← Fin.sum_univ_eq_sum_range,full,zero] at tel
  unfold label
  simp_rw [adjacent]
  rw [tel,add_sub_cancel]

theorem label_inj :
    Function.Injective (fun a : P × Increments p K => label K a.1 a.2) := by
  rintro ⟨r,D⟩ ⟨s,E⟩ eq
  change label K r D = label K s E at eq
  have h := congrFun eq 0
  rw [root,root] at h
  apply Prod.ext h
  funext i c
  apply Subtype.ext
  change (D i c).val = (E i c).val
  rw [← increment K r D,← increment K s E,eq]

end HallShift.Tree
