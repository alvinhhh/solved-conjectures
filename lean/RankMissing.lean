import RankGrid

set_option autoImplicit false

noncomputable section
namespace RankElection
open scoped Classical
open RankCuts Finset

def missing {s : ℕ} (W : Finset (Name s)) : Finset (Row s) :=
  univ.filter fun j => rowName j ∉ W

private theorem count_rows {C : Type*} [DecidableEq C] (f : C → Family) (W : Finset C) :
    (W.filter fun c => f c = .row).card + (project f W).t = W.card := by
  simp only [project, Counts.t]
  induction W using Finset.induction_on with
  | empty => simp
  | @insert c W hc ih =>
    have hn (p : C → Prop) [DecidablePred p] : c ∉ W.filter p :=
      fun h => hc (mem_filter.mp h).1
    have inc (p : C → Prop) [DecidablePred p] :
        ((insert c W).filter p).card = (W.filter p).card + if p c then 1 else 0 := by
      by_cases h : p c <;> simp [filter_insert, h, hn p]
    simp only [inc, card_insert_of_notMem hc]
    cases hf : f c <;>
      simp [Family.isB] at ih ⊢ <;> omega

theorem missing_card {s : ℕ} (W : Finset (Name s)) (hw : W.card = seats s) :
    (missing W).card = (project category W).t := by
  let R := univ.filter fun j : Row s => rowName j ∈ W
  have hin : Function.Injective (rowName (s := s)) :=
    fun _ _ h => Sum.inl.inj (Sum.inl.inj h)
  have him : R.image rowName = W.filter fun c => category c = .row := by
    ext c
    simp only [R, mem_image, mem_filter, mem_univ, true_and]
    rcases c with (j | (j | ⟨(i | (_ | _)), a⟩)) | v <;>
      simp [rowName, category, family]
  have h := count_rows category W
  rw [← him, card_image_of_injective _ hin, hw] at h
  have hr : R.card + (missing W).card = seats s := by
    unfold R missing
    rw [card_filter_add_card_filter_not, card_univ, row_card]
  omega

theorem unused_no_b {s : ℕ} {W : Finset (Name s)} {i : Column}
    (hi : i ∈ unused category W) {c : Name s} (hc : c ∈ W) : category c ≠ .B i := by
  intro hf
  apply (mem_sdiff.mp hi).2
  refine mem_image.mpr ⟨c, mem_filter.mpr ⟨hc, ?_⟩, ?_⟩
  all_goals rw [hf]; rfl

end RankElection
