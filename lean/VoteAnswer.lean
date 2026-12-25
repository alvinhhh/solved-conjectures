import VoteLines
import VoteMinimal

namespace RigidVote

variable {r : ℕ} {w : Grid r → ℤ} {T : ℤ} {i : Fin r}

/-- In any almost homogeneous representation columns have one common
weight. Every row would have to weigh at least as much. The special row
wins on its own and is strictly heavier, contradicting equal totals. -/
theorem not_almost (hr : 3 ≤ r) (h : Rigid w T)
    (hw : Weighted (contest w T i)) : ¬ Almost (contest w T i) := by
  rintro ⟨v,g,q,a,alone,_,hom⟩
  have ec (j : Fin r) : (∑ p ∈ col j, v p) = a - g :=
    eq_sub_of_add_eq (hom _ (hw.minimal (column_swing hr h j)))
  have lt : a - g < q := by
    rw [← ec i]
    exact lt_of_not_ge (fun ge => (column_swing (i := i) hr h i).1 ((alone _).mpr ge))
  have big : q ≤ ∑ p ∈ row i, v p := (alone _).mp (Or.inr rfl)
  have er (j : Fin r) : a - g ≤ ∑ p ∈ row j, v p := by
    by_cases e : j = i
    · subst j
      exact (lt.le.trans big)
    · have eq := (h (row j)).mpr (Or.inl ⟨j,rfl⟩)
      have swing : Swing (contest w T i) (row j) :=
        ⟨fun win => win.elim (not_lt.mpr eq.le) (row_ne e), eq.ge⟩
      exact (eq_sub_of_add_eq (hom _ (hw.minimal swing))).ge
  have totals := balanced (A := row) (B := col) v
    (fun p => (row_count p).trans (column_count p).symm)
  have equal := (same_weight (fun j => ∑ p ∈ row j, v p)
    (fun j => ∑ p ∈ col j, v p) (a-g) totals er (fun j => (ec j).le)).1 i
  exact (lt.trans_le big).ne equal.symm

theorem grid_cover (hr : 3 ≤ r) (h : Rigid w T)
    (hw : Weighted (contest w T i)) : Cover (contest w T i) :=
  ⟨⟨col i,hw.minimal (column_swing hr h i)⟩, fun p =>
    ⟨col p.2, by simp [col], hw.minimal (column_swing hr h p.2)⟩⟩

def Example (G : Game r) : Prop :=
  Weighted G ∧ Least G ∧ Cover G ∧ ¬ Almost G

/-- Arbitrarily prescribed shortest certificate lengths on weighted games
with a least player and no dummies. -/
theorem exact_length (r : ℕ) (hr : 3 ≤ r) :
    ∃ G : Game r, Example G ∧ Certificate G r ∧ ∀ n, Certificate G n → r ≤ n := by
  obtain ⟨w,W,T,Q,i,_,hQ,hw,magic_level,plus,alone⟩ := weighted r hr
  have rep : Weighted (contest w T i) :=
    ⟨W,r,Q,by omega,hQ,hw,fun s => (alone s).symm,fun s => (plus s).symm⟩
  exact ⟨_, ⟨rep,rep.least,grid_cover hr magic_level rep,not_almost hr magic_level rep⟩,
    rows_and_columns hr magic_level i, fun _ => shortest magic_level⟩

/-- Negative answer to the bounded-length question after Corollary 11. -/
theorem no_constant :
    ¬ ∃ J : ℕ, ∀ r : ℕ, ∀ G : Game r, Example G → ∃ n ≤ J, Certificate G n := by
  rintro ⟨J,all⟩
  obtain ⟨G,h,_,lower⟩ := exact_length (J+3) (by omega)
  obtain ⟨n,le,c⟩ := all _ G h
  have := lower n c
  omega

end RigidVote

#print axioms RigidVote.not_almost
#print axioms RigidVote.grid_cover
#print axioms RigidVote.Example
#print axioms RigidVote.exact_length
#print axioms RigidVote.no_constant
