import PrimaryTri
import PrimarySmall
import PrimaryFour

namespace PrimaryTrans

def AtMostThree (X : Type) : Prop :=
  ∀ a d b c : X, a ≠ d → ¬ Spare a d b c

private theorem pair_bound {X : Type} (s : PairSpace X) : AtMostThree X := by
  intro a d b c ad p
  rcases s a d b with h | h | h
  · exact ad h
  · exact p.ab h
  · exact p.db h

private theorem tri_bound : AtMostThree Tri := by
  intro x y z w ad p
  cases x <;> cases y <;> cases z <;> cases w <;>
    first
    | exact ad rfl
    | exact p.ab rfl
    | exact p.ac rfl
    | exact p.db rfl
    | exact p.dc rfl
    | exact p.bc rfl

private theorem reindex_bound {X : Type} (e : Reindex X Tri) : AtMostThree X := by
  have inj : ∀ ⦃u v⦄, e.toFun u = e.toFun v → u = v := by
    intro a b h
    exact (e.left a).symm.trans ((congrArg e.invFun h).trans (e.left b))
  intro a d b c ad p
  exact tri_bound (e.toFun a) (e.toFun d) (e.toFun b) (e.toFun c)
    (fun h => ad (inj h))
    ⟨fun h => p.ab (inj h), fun h => p.ac (inj h),
      fun h => p.db (inj h), fun h => p.dc (inj h), fun h => p.bc (inj h)⟩

private theorem reindex_of_cover {X : Type} {a d b : X}
    (ad : a ≠ d) (ab : a ≠ b) (db : d ≠ b)
    (cover : ∀ x : X, x = a ∨ x = d ∨ x = b) : Nonempty (Reindex X Tri) := by
  letI := Classical.typeDecidableEq X
  refine ⟨⟨(fun x => if x = a then Tri.a else if x = d then Tri.b else Tri.c),
    (fun i => match i with | .a => a | .b => d | .c => b), ?_, ?_⟩⟩
  · intro x
    rcases cover x with h | h | h <;> rw [h] <;>
      simp [Ne.symm ad, Ne.symm ab, Ne.symm db]
  · intro i
    cases i <;> simp [Ne.symm ad, Ne.symm ab, Ne.symm db]

private theorem split_of_no_spare {X : Type} {a d : X}
    (ad : a ≠ d) (no : ∀ b c : X, ¬ Spare a d b c) :
    PairSpace X ∨ Nonempty (Reindex X Tri) := by
  by_cases third : ∃ b : X, a ≠ b ∧ d ≠ b
  · obtain ⟨b, ab, db⟩ := third
    have cover : ∀ x : X, x = a ∨ x = d ∨ x = b := by
      intro x
      apply Classical.or_iff_not_imp_left.mpr
      intro xa
      apply Classical.or_iff_not_imp_left.mpr
      intro xd
      apply Classical.byContradiction
      intro xb
      exact no b x ⟨ab, Ne.symm xa, db, Ne.symm xd, Ne.symm xb⟩
    exact Or.inr (reindex_of_cover ad ab db cover)
  · have cover : ∀ x : X, x = a ∨ x = d := by
      intro x
      apply Classical.or_iff_not_imp_left.mpr
      intro xa
      apply Classical.byContradiction
      intro xd
      exact third ⟨x, Ne.symm xa, Ne.symm xd⟩
    left
    intro u v w
    rcases cover u with rfl | rfl <;>
      rcases cover v with rfl | rfl <;>
      rcases cover w with rfl | rfl <;>
        first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl)

theorem classification_of_three
    (small : ∀ {X : Type} {K : Family X}, GroupOn K → Reindex X Tri →
      (Good K ↔ Trivial K ∨ Full K))
    {X : Type} {G : Family X} (H : GroupOn G) :
    Good G ↔ Trivial G ∨ (AtMostThree X ∧ Full G) := by
  by_cases ht : Trivial G
  · constructor
    · intro _
      exact Or.inl ht
    · intro _
      exact trivial_good ht
  · have moved : ∃ g : X → X, G g ∧ ∃ a : X, a ≠ g a := by
      apply Classical.byContradiction
      intro no
      apply ht
      intro g hg
      funext a
      change g a = a
      apply Classical.byContradiction
      intro ha
      exact no ⟨g, hg, a, Ne.symm ha⟩
    obtain ⟨g, hg, a, ad⟩ := moved
    constructor
    · intro good
      rcases split_of_no_spare ad (fun b c p => obstruction H hg ad p good) with
        s | hindex
      · exact Or.inr ⟨pair_bound s, PairSpace.full s H hg ad⟩
      · obtain ⟨e⟩ := hindex
        have full : Full G := ((small H e).mp good).resolve_left ht
        exact Or.inr ⟨reindex_bound e, full⟩
    · intro h
      rcases h with triv | ⟨bound, full⟩
      · exact trivial_good triv
      · rcases split_of_no_spare ad (fun b c => bound a (g a) b c ad) with
          s | hindex
        · exact PairSpace.good G s
        · obtain ⟨e⟩ := hindex
          exact (small H e).mpr (Or.inr full)

end PrimaryTrans
