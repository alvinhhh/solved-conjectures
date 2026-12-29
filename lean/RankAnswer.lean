import RankPaths

/-! The lower bound for both path axioms. The real threshold is strict at
59/29, and the finite example at s = 12 already excludes the factor two. -/
set_option autoImplicit false

noncomputable section
namespace RankElection
open scoped Classical
open RankCuts Finset

/-- A concrete election with integral quota and disjoint committees.
Both endpoints are exactly proportional at every prefix. Even the weaker
approximate path requirement fails. -/
def ExampleAt (s : ℕ) (α : ℝ) : Prop :=
  0 < seats s ∧ 0 < quota s ∧ seats s ≤ Fintype.card (Name s) ∧
  Fintype.card (Voter s) = seats s * quota s ∧
  ∃ (P : Poll s) (W T : Finset (Name s)),
    W.card = seats s ∧ T.card = seats s ∧ Disjoint W T ∧
    PJR P (quota s) W ∧ PJR P (quota s) T ∧
    JR P (quota s) 1 W ∧ JR P (quota s) 1 T ∧
    ¬ Path P (seats s) (quota s) α W T ∧
    ¬ PlusPath P (seats s) (quota s) α W T

theorem at_scale {s : ℕ} {α : ℝ} (hs : 12 ≤ s) (hp : 0 < α) (ha : α ≤ ratio s) :
    ExampleAt s α := by
  obtain ⟨P,h⟩ := layout_exists s
  have hsz : 0 < seats s := by unfold seats; omega
  have hq : 0 < quota s := by unfold quota; omega
  have hc := card_le_univ (rows s)
  rw [rows_card] at hc
  have hr := assignment_pjr (h.rows_assignment (by omega))
  have hn := assignment_pjr (h.next_assignment (by omega))
  have hx := h.no_path hs ha
  refine ⟨hsz,hq,hc,voter_card s,P,rows s,nexts s,rows_card s,nexts_card s,?_,
    hr,hn,pjr_jr hq hr,pjr_jr hq hn,hx,fun p => hx (p.weak hp hq)⟩
  apply disjoint_left.mpr
  intro c hm hm'
  obtain ⟨a,_,rfl⟩ := mem_image.mp hm
  obtain ⟨b,_,he⟩ := mem_image.mp hm'
  cases he

theorem no_factor_two : ExampleAt 12 2 :=
  at_scale le_rfl (by norm_num) ratio_twelve.ge

/-- For every factor below 59/29 there are arbitrarily large examples.
There is no claim at the limiting factor itself. -/
theorem counterexamples (α : ℝ) (hα : 1 ≤ α) (ht : α < 59 / 29) (n : ℕ) :
    ∃ s, n < seats s ∧ ExampleAt s α := by
  obtain ⟨s,hns,hs,ha,_⟩ := unbounded_obstruction ht n
  exact ⟨s,by unfold seats; omega,at_scale hs (lt_of_lt_of_le zero_lt_one hα) ha⟩

end RankElection
