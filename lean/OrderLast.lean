import RepeatAnswer
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Last-edge lower bounds with and without repetitions. -/
namespace OrderCover
open Finset
variable {α : Type*} [DecidableEq α]

/-- The first and last labels are both allowed. -/
def ordinaryCover (V : Finset α) (E : Finset (Edge α)) : Prop :=
  ∀ U ⊆ V, ∀ x ∈ U, ∃ v w : List α, w.Nodup ∧ w.toFinset = U ∧
    (w.head? = some x ∨ w.reverse.head? = some x) ∧ trace v w ⊆ E

/-- This lower-bound hypothesis even forgets the marked letter. -/
def setCover (V : Finset α) (E : Finset (Edge α)) : Prop :=
  ∀ U ⊆ V, U.Nonempty → ∃ v w : List α, w.toFinset = U ∧ trace v w ⊆ E

private theorem finish_snoc (v w : List α) (x : α) :
    finish v (w ++ [x]) = move (finish v w) x := by
  simp [finish]

private theorem last_step (v w : List α) (ne : w ≠ []) :
    ∃ e ∈ trace v w, move e.1 e.2 = finish v w := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w x _ =>
    exact ⟨(finish v w,x), by simp [trace_append,trace], (finish_snoc ..).symm⟩

private theorem recency (v w : List α) :
    (finish [] w).Nodup ∧ (finish [] w).toFinset = w.toFinset ∧
    finish [] w <+: finish v w := by
  induction w using List.reverseRecOn with
  | nil => simp [finish]
  | append_singleton w x ih =>
    rw [finish_snoc,finish_snoc]
    obtain ⟨nd,hs,hp⟩ := ih
    refine ⟨List.nodup_cons.mpr ⟨nd.not_mem_erase, nd.erase _⟩,?_,?_⟩
    · have eq : (move (finish [] w) x).toFinset = insert x (finish [] w).toFinset := by
        by_cases h : x ∈ finish [] w
        · rw [insert_eq_of_mem (List.mem_toFinset.mpr h)]
          exact Finset.ext fun y => by
            simp only [List.mem_toFinset]
            exact (List.perm_cons_erase h).symm.mem_iff
        · simp [move,List.erase_of_not_mem h]
      simp [eq,hs]
    · obtain ⟨l,h⟩ := hp.erase x
      exact ⟨l, by simp [move,h]⟩

theorem target_prefix (v w : List α) :
    ((finish v w).take w.toFinset.card).toFinset = w.toFinset := by
  obtain ⟨nd,he,l,e⟩ := recency v w
  rw [← he,List.toFinset_card_of_nodup nd,← e,List.take_left]

private theorem no_repeats (v w : List α) (nd : w.Nodup) :
    (finish v w).take w.toFinset.card = w.reverse := by
  have eq : finish [] w = w.reverse := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w x ih =>
      obtain ⟨nw,_,h⟩ := List.nodup_append.mp nd
      have hx : x ∉ w := fun hx => h x hx x (by simp) rfl
      simp [finish_snoc, ih nw,move,List.erase_of_not_mem (show x ∉ w.reverse by simpa)]
  obtain ⟨l,e⟩ := (recency v w).2.2
  rw [eq] at e
  rw [List.toFinset_card_of_nodup nd,← e,← List.length_reverse (as := w),List.take_left]

/-- The target prefix recovers the set even for arbitrary repeated letters. -/
theorem repeated_lower (V : Finset α) (E : Finset (Edge α)) (m : ℕ)
    (hm : 0 < m) (cov : setCover V E) : V.card.choose m ≤ E.card := by
  let key : Edge α → Finset α := fun e => ((move e.1 e.2).take m).toFinset
  rw [← card_powersetCard]
  apply le_trans _ (card_image_le (s := E) (f := key))
  apply card_le_card
  intro U hU
  obtain ⟨sub,hu⟩ := mem_powersetCard.mp hU
  obtain ⟨v,w,hw,inc⟩ := cov U sub (card_pos.mp (by omega))
  have hp : w.toFinset.card = m := hw ▸ hu
  obtain ⟨e,h,e'⟩ := last_step v w (by intro z; simp [z] at hp; omega)
  exact mem_image.mpr ⟨e,inc h,by unfold key; rw [e',← hp,target_prefix,hw]⟩

private def ends (v : List α) : Finset α :=
  v.head?.toFinset ∪ v.reverse.head?.toFinset

theorem ordinary_lower (V : Finset α) (E : Finset (Edge α)) (m : ℕ)
    (cov : ordinaryCover V E) :
    V.card.choose m * ((m+1)/2) ≤ E.card := by
  let word : Edge α → List α := fun e => (move e.1 e.2).take m
  let key := fun e => (word e).toFinset
  let level := V.powersetCard m
  have one (U : Finset α) (hU : U ∈ level) :
      (m+1)/2 ≤ (E.filter (fun e => key e = U)).card := by
    obtain ⟨sub,hu⟩ := mem_powersetCard.mp hU
    let F := E.filter fun e => key e = U
    have inc : U ⊆ F.biUnion fun e => ends (word e) := by
      intro x hx
      obtain ⟨v,w,nd,hw,hxw,htr⟩ := cov U sub x hx
      obtain ⟨e,he,eq⟩ := last_step v w (by intro z; simp [z] at hxw)
      have hwe : word e = w.reverse := by
        unfold word
        rw [eq,← hu,← hw,no_repeats v w nd]
      refine mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨htr he,?_⟩,?_⟩
      · simp [key,hwe,hw]
      · rcases hxw with h | h <;> simp [ends,hwe,h]
    have le := (card_le_card inc).trans (card_biUnion_le_card_mul F _ 2 (by
      intro e _
      unfold ends
      apply le_trans (card_union_le _ _)
      cases (word e).head? <;> cases (word e).reverse.head? <;> simp))
    change _ ≤ F.card
    omega
  have s := sum_le_sum one
  rw [sum_card_fiberwise_eq_card_filter, sum_const] at s
  rw [← card_powersetCard]
  change level.card * ((m+1)/2) ≤ _ at s
  exact s.trans (card_filter_le ..)

end OrderCover

#print axioms OrderCover.ordinaryCover
#print axioms OrderCover.setCover
#print axioms OrderCover.target_prefix
#print axioms OrderCover.repeated_lower
#print axioms OrderCover.ordinary_lower
