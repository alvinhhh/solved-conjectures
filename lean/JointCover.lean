import JointVolume

namespace JointCode
open Finset

variable {I Q : Type*} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]

/-- Disjointness formulation of joint correction and detection (Theorem 3.4). -/
def corrects (C : Finset (I → Q)) (c s : ℕ) :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ z : I → Q,
    hammingDist x z ≤ c → c+s < hammingDist y z

/-- Equality in (4). The ring size is the difference of two ball volumes. -/
def perfect (C : Finset (I → Q)) (c s : ℕ) :=
  let V := volume (Fintype.card Q) (Fintype.card I)
  corrects C c s ∧ C.card * V c + (V (c+s) - V c) = Fintype.card Q ^ Fintype.card I

variable {C : Finset (I → Q)} {x y : I → Q} {c s : ℕ}

theorem in_ball (x z : I → Q) (c : ℕ) : z ∈ ball x c ↔ hammingDist x z ≤ c := by
  simp [ball]

/-- Saturation gives a partition with the larger ball at any chosen center. -/
theorem fill (hyp : perfect C c s) (hy : y ∈ C) :
    ball y (c+s) ∪ (C.erase y).biUnion (fun w => ball w c) = univ := by
  have sep := hyp.1
  have hdis : Disjoint (ball y (c+s)) ((C.erase y).biUnion fun w => ball w c) := by
    refine disjoint_left.mpr fun z hz h => ?_
    obtain ⟨w,hw,hz'⟩ := mem_biUnion.mp h
    exact (sep w (mem_erase.mp hw).2 y hy (mem_erase.mp hw).1 z
      ((in_ball _ _ _).mp hz')).not_ge ((in_ball _ _ _).mp hz)
  have hd : (↑(C.erase y) : Set (I → Q)).PairwiseDisjoint fun w => ball w c := by
    intro v hv w hw hne
    refine disjoint_left.mpr fun z hvz hwz => ?_
    have low := sep v (mem_erase.mp hv).2 w (mem_erase.mp hw).2 hne z
      ((in_ball _ _ _).mp hvz)
    have hi := (in_ball _ _ _).mp hwz
    omega
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_union_of_disjoint hdis, card_biUnion hd, card_univ, Fintype.card_fun]
  simp_rw [ball_count, sum_const, smul_eq_mul]
  have hle : (ball y c).card ≤ (ball y (c+s)).card := by
    apply card_le_card
    exact fun z hz => (in_ball _ _ _).mpr (((in_ball _ _ _).mp hz).trans (by omega))
  rw [ball_count, ball_count] at hle
  have eq := hyp.2
  rw [← card_erase_add_one hy, Nat.add_mul, Nat.one_mul] at eq
  omega

theorem common_ring (hyp : perfect C c s) (hx : x ∈ C) (hy : y ∈ C)
    (z : I → Q) (hr : c < hammingDist x z) (hs : hammingDist x z ≤ c+s) :
    hammingDist y z ≤ c+s := by
  have h : z ∈ ball y (c+s) ∪ (C.erase y).biUnion (fun w => ball w c) := by
    rw [fill hyp hy]
    exact mem_univ _
  rcases mem_union.mp h with h|h
  · exact (in_ball _ _ _).mp h
  obtain ⟨w,hw,hz⟩ := mem_biUnion.mp h
  have near := (in_ball _ _ _).mp hz
  by_cases h : w = x
  · subst w
    omega
  exact False.elim ((hyp.1 w (mem_erase.mp hw).2 x hx h z near).not_ge hs)

end JointCode

#print axioms JointCode.corrects
#print axioms JointCode.perfect
#print axioms JointCode.in_ball
#print axioms JointCode.fill
#print axioms JointCode.common_ring
