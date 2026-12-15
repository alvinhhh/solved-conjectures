import JointEdge

namespace JointCode
open Finset
variable {I Q : Type*} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
variable {C : Finset (I → Q)} {x y : I → Q} {c s : ℕ}

omit [DecidableEq I] in
theorem complementary (two : Fintype.card Q = 2) (op : ∀ i, x i ≠ y i) (z : I → Q) :
    hammingDist x z + hammingDist y z = Fintype.card I := by
  have hy : (univ.filter fun i => y i ≠ z i) =
      (univ.filter fun i => ¬(x i ≠ z i)) := by
    ext i
    have full : ({x i, y i} : Finset Q) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_pair (op i), card_univ, two])
    have either : z i ∈ ({x i, y i} : Finset Q) := full.symm ▸ mem_univ _
    rcases mem_insert.mp either with h|h
    · simp [h, (op i).symm]
    · simp [mem_singleton.mp h, op i]
  unfold hammingDist
  rw [hy, card_filter_add_card_filter_not, card_univ]

theorem opposite (hyp : perfect C c s) (hs : 0 < s)
    (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) : ∀ i, x i ≠ y i := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  intro i
  by_cases h : x i = x j
  · have he := only_symbol hyp hs hx hy hne i (y j) (h ▸ hj)
    rwa [h,he]
  rw [only_symbol hyp hs hx hy hne i (x j) h]
  exact h

theorem parameters (hyp : perfect C c s) (hs : 0 < s)
    (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) : Fintype.card I = 2*c+s+1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  obtain ⟨z,w,hz,hw,h1,h2,_⟩ := exit_edge hyp hs hx hy hne i (y i) hi
  have add := complementary (binary hyp hs hx hy hne) (opposite hyp hs hx hy hne)
  have := add z
  have := add w
  omega

private theorem pair_perfect (two : Fintype.card Q = 2) (hn : Fintype.card I = 2*c+s+1)
    (op : ∀ i, x i ≠ y i) : perfect {x,y} c s := by
  have add (z : I → Q) := (complementary two op z).trans hn
  have ne : x ≠ y := by
    intro e
    have eq := add y
    rw [e,hammingDist_self] at eq
    omega
  constructor
  · intro u hu v hv hne z hz
    have h := add z
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> first | contradiction | omega
  · have both : ball x c ∪ ball y (c+s) = univ := by
      ext z
      simp only [mem_union, in_ball, mem_univ, iff_true]
      have := add z
      omega
    have dis : Disjoint (ball x c) (ball y (c+s)) := by
      refine disjoint_left.mpr fun z hz h => ?_
      rw [in_ball] at hz h
      have := add z
      omega
    have eq := congrArg Finset.card both
    rw [card_union_of_disjoint dis, ball_count, ball_count, card_univ, Fintype.card_fun] at eq
    have le : (ball x c).card ≤ (ball x (c+s)).card :=
      card_le_card fun z hz => (in_ball _ _ _).mpr (((in_ball _ _ _).mp hz).trans (by omega))
    rw [ball_count, ball_count] at le
    rw [card_pair ne]
    omega

/-- The nontrivial joint perfect codes with a positive detection range are
exactly the binary antipodal pairs of the specified length. -/
theorem classification (count : 1 < C.card) (hs : 0 < s) :
    perfect C c s ↔ Fintype.card Q = 2 ∧ Fintype.card I = 2*c+s+1 ∧
      ∃ x y, C = {x,y} ∧ ∀ i, x i ≠ y i := by
  constructor
  · intro hyp
    obtain ⟨x,y,hx,hy,ne⟩ := one_lt_card_iff.mp count
    have op := opposite hyp hs hx hy ne
    refine ⟨binary hyp hs hx hy ne, parameters hyp hs hx hy ne, x, y, ?_, op⟩
    ext w
    simp only [mem_insert, mem_singleton]
    constructor
    · intro h
      by_cases e : w = x
      · exact Or.inl e
      exact Or.inr (funext fun i => only_symbol hyp hs hx h (Ne.symm e) i (y i) (op i))
    rintro (rfl|rfl) <;> assumption
  · rintro ⟨two,hn,x,y,rfl,op⟩
    exact pair_perfect two hn op

end JointCode

#print axioms JointCode.complementary
#print axioms JointCode.opposite
#print axioms JointCode.parameters
#print axioms JointCode.classification
