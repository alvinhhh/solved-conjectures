import InductionCases
import SliceFinish

/-! Matching upper bound and attainment of the mixed additive triple count over F₃. -/
open Finset TernaryWitness
open TernarySlice (countTarget)
universe u
namespace JohnsonRavi

variable {V : Type u} [AddCommGroup V] [Module (ZMod 3) V] [Fintype V] [DecidableEq V]

private theorem half_case (A B : Finset V) {d L : ℕ} (he : L = 3^d)
    (hs : L < A.card) (hs' : A.card ≤ 3*L) (ht : 2*B.card ≤ Fintype.card V)
    (ih : ∀ m < Fintype.card V, AtSize.{u} m) :
    (countTarget L A.card B.card : ℝ) ≤ loss A B := by
  have hL : 0 < L := by rw [he]; positivity
  cases d with
  | zero =>
    rw [he, pow_zero]
    exact base_scale A B
  | succ d =>
    let q := 3^d
    have hq : 0 < q := by unfold q; positivity
    have heq : L = 3*q := by rw [he,pow_succ,mul_comm]
    rcases (ambient he (hs.trans_le (card_le_univ A))).2 with h | h
    · exact direct A B hL hs hs' ht (Or.inr h)
    rcases le_or_gt B.card L with hb | hb
    · exact direct A B hL hs hs' ht (Or.inl hb)
    rcases le_or_gt B.card (2*L) with hb' | hb'
    · exact projection_case A B (d := d) rfl heq h hs hs' hb hb' ih
    refine TernarySlice.hyperplane_step_real A B hq heq h hb' ht hs.le hs' ?_
    intro W _ _ _ _ hcard _ C D k hk hlo hhi
    have hw : Fintype.card W < Fintype.card V := by omega
    rcases hk with hk | hk <;> subst k
    · exact ih _ hw W rfl C D d q rfl hlo hhi
    · exact ih _ hw W rfl C D (d+1) _ he hlo hhi

/-- Strong induction on the order of the ambient space, uniform in its type.
Both recursive spaces have one third of the original order. -/
theorem all_sizes (N : ℕ) : AtSize.{u} N := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro V _ _ _ _ hN A B d L he hs hs'
    subst N
    rcases le_or_gt (2*B.card) (Fintype.card V) with ht | ht
    · exact half_case A B he hs hs' ht ih
    have hb : 2*Bᶜ.card ≤ Fintype.card V := by rw [card_compl]; omega
    have h := half_case A Bᶜ he hs hs' hb ih
    have hd := (ambient he (hs.trans_le (card_le_univ A))).1
    have hL : 0 < L := by rw [he]; positivity
    rwa [loss_compl, card_compl, count_compl hL hd (card_le_univ B)] at h

theorem loss_lower_scale (A B : Finset V) {d L : ℕ} (he : L = 3^d)
    (hs : L < A.card) (hs' : A.card ≤ 3*L) :
    ((E L B.card + (A.card-L)*U L B.card : ℕ) : ℝ) ≤ loss A B :=
  all_sizes _ V rfl A B d L he hs hs'

theorem loss_lower (A B : Finset V) :
    (minimumLoss A.card B.card : ℝ) ≤ loss A B := by
  unfold minimumLoss
  split
  · rw [Nat.cast_zero]
    exact loss_nonneg A B
  · obtain ⟨hl,hu⟩ := scale (s := A.card) (by omega)
    exact loss_lower_scale A B (d := exponent A.card) rfl hl hu

omit [Module (ZMod 3) V] [Fintype V] in
/-- On a fixed pair of sizes, any lower bound on loss is an upper bound
on triples once a pair attaining the corresponding balance is given. -/
private theorem compare_counts (A B C D : Finset V) (ha : C.card = A.card)
    (hb : D.card = B.card) (h : loss C D ≤ loss A B) : triples A B ≤ triples C D := by
  have hc := triples_add_loss C D
  rw [ha,hb] at hc
  apply (Nat.cast_le (α := ℝ)).mp
  linarith only [h,hc,triples_add_loss A B]

theorem upper_scale (A B : Finset V) {d L : ℕ} (he : L = 3^d)
    (hs : L < A.card) (hs' : A.card ≤ 3*L) :
    triples A B ≤ proposed L A.card B.card := by
  obtain ⟨C,D,ha,hb,hc,hd⟩ := witness_scale V he hs hs' (card_le_univ A) (card_le_univ B)
  rw [← hc]
  exact compare_counts A B C D ha hb (hd.le.trans (loss_lower_scale A B he hs hs'))

/-- Universal upper bound including empty sets, singleton shift sets and full sets. -/
theorem upper (A B : Finset V) : triples A B ≤ target A.card B.card := by
  obtain ⟨C,D,ha,hb,hc,hd⟩ := witness V (card_le_univ A) (card_le_univ B)
  rw [← hc]
  exact compare_counts A B C D ha hb (hd.le.trans (loss_lower A B))

/-- Both extremal values, attained simultaneously for every feasible size pair. -/
theorem sharp (V : Type u) [AddCommGroup V] [Module (ZMod 3) V] [Fintype V] [DecidableEq V]
    {s t : ℕ} (hs : s ≤ Fintype.card V) (ht : t ≤ Fintype.card V) :
    (∀ A B : Finset V, A.card = s → B.card = t →
      triples A B ≤ target s t ∧ (minimumLoss s t : ℝ) ≤ loss A B) ∧
    (∃ A B : Finset V, A.card = s ∧ B.card = t ∧
      triples A B = target s t ∧ loss A B = (minimumLoss s t : ℝ)) := by
  refine ⟨?_, witness V hs ht⟩
  rintro A B rfl rfl
  exact ⟨upper A B, loss_lower A B⟩

/-- The maximum of the mixed additive triple spectrum at the specified sizes. -/
theorem maximum (V : Type u) [AddCommGroup V] [Module (ZMod 3) V] [Fintype V] [DecidableEq V]
    {s t : ℕ} (hs : s ≤ Fintype.card V) (ht : t ≤ Fintype.card V) :
    IsGreatest {p : ℕ | ∃ A B : Finset V, A.card = s ∧ B.card = t ∧ triples A B = p}
      (target s t) := by
  obtain ⟨hub, A, B, ha, hb, hc, _⟩ := sharp V hs ht
  refine ⟨⟨A, B, ha, hb, hc⟩, ?_⟩
  rintro _ ⟨C, D, hC, hD, rfl⟩
  exact (hub C D hC hD).1

end JohnsonRavi
