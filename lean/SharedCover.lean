import SharedTrace
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
namespace OrderCover
open Finset
variable {α ι : Type*} [DecidableEq α]

theorem branch_bound (v : List α) {U B R : Finset α} (sub : B ∪ R ⊆ U)
    (disj : Disjoint B R) : (branch v U B R).card ≤ U.card - B.card := by
  have le := card_le_card sub
  rw [card_union_of_disjoint disj] at le
  unfold branch fan
  refine (card_union_le _ _).trans ((Nat.add_le_add (trace_bound _ _) card_image_le).trans ?_)
  rw [length_toList,card_sdiff_of_subset sub,card_union_of_disjoint disj]
  omega

theorem row_bound (seed core : List α) {U B T : Finset α}
    (hB : B ⊆ U \ T) (hT : T ⊆ U) :
    (row seed core U B T).card ≤ core.length + 2 ^ T.card * (U.card - B.card) := by
  unfold row
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · simpa using trace_bound seed core.reverse
  rw [← card_powerset T]
  apply card_biUnion_le_card_mul
  intro R hr
  have rt := mem_powerset.mp hr
  exact branch_bound _ (union_subset (hB.trans sdiff_subset) (rt.trans hT))
    (disjoint_left.mpr fun _ b r => (mem_sdiff.mp (hB b)).2 (rt r))

/-- A family of prefix chains covering the core cube. -/
def covers (C : Finset α) (J : Finset ι) (core : ι → List α) (B : ι → Finset α) :=
  ∀ A ⊆ C, ∃ j ∈ J, ∃ pre rest : List α, core j = pre ++ rest ∧
    pre.Nodup ∧ pre.toFinset = A ∧ B j ⊆ A

def edges (U T : Finset α) (J : Finset ι) (core seed : ι → List α) (B : ι → Finset α) :=
  J.biUnion fun j => row (seed j) (core j) U (B j) T

/-- Every requested set has a suffix of a shared history, a branch
through its extra labels and one final move. The bound counts distinct
source-order and label pairs, before dropping any loops. -/
theorem shared_cover {U T : Finset α} {J : Finset ι} {core : ι → List α}
    {B : ι → Finset α} (seed : ι → List α)
    (h : covers (U \ T) J core B) (hB : ∀ j ∈ J, B j ⊆ U \ T) (hT : T ⊆ U) :
    (∀ S ⊆ U, ∀ x ∈ U, x ∉ S → serves (edges U T J core seed B) S x) ∧
    (edges U T J core seed B).card ≤
      ∑ j ∈ J, ((core j).length + 2 ^ T.card * (U.card - (B j).card)) := by
  constructor
  · intro S su x hx ex
    obtain ⟨j,hj,pre,rest,eq,nd,mem,bot⟩ := h (S \ T) (by
      intro y hy
      obtain ⟨ys,yt⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨su ys,yt⟩)
    have split : pre.toFinset ∪ (S ∩ T) = S := by
      rw [mem]
      apply Finset.ext
      intro a
      simp only [mem_union,mem_sdiff,mem_inter]
      tauto
    have r : serves (row (seed j) (core j) U (B j) T) S x := by
      rw [eq]
      have pr := row_serves (seed j) pre rest U (B j) T (S ∩ T) x nd (by
        intro y hy hr
        have yt := mem_inter.mp hr
        exact (mem_sdiff.mp (mem ▸ List.mem_toFinset.mpr hy : y ∈ S \ T)).2 yt.2)
        (by rw [mem]; exact bot) inter_subset_right hx (by rwa [split])
      rwa [split] at pr
    obtain ⟨v,w,wnd,ws,t⟩ := r
    exact ⟨v,w,wnd,ws,t.trans (subset_biUnion_of_mem (fun l => row (seed l) (core l) U (B l) T) hj)⟩
  unfold edges
  exact card_biUnion_le.trans (sum_le_sum fun j hj => row_bound _ _ (hB j hj) hT)

end OrderCover

#print axioms OrderCover.branch_bound
#print axioms OrderCover.row_bound
#print axioms OrderCover.covers
#print axioms OrderCover.edges
#print axioms OrderCover.shared_cover
