import NestedSpace
import NestedPlay
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Failure on atomic replacements at every constant, even in finite integer metrics with all sites feasible. -/
noncomputable section
namespace ReplacementPF.Nested
open Finset
open scoped Classical

variable {X Y I : Type} {L R j q D t m : ℕ}


theorem no_win [Fintype X] [Fintype I] {r : ℕ} {d : Metric X} {f : Metric (Site X I)}
    (a : Scale d f r R L) (tree : Tree d R R univ) (enough : Fintype.card X/2 < Fintype.card I)
    (P : Rule (Site X I)) : ¬ Wins f r (quotaK X I) P := by
  intro win
  have even : Fintype.card X % 2 = 0 := by simpa only [card_univ] using tree.basic.2
  let S := fun Q C => Realized P Q C ∧ Q.card % 2 = 0
  have surv : Survival (fun _ _ => True) S := by
    constructor
    · intro Q C h
      exact h.1.bound even h.2
    intro Q C B h m
    obtain ⟨F,sub,w⟩ := h.1.reduce a win enough m.2.1.1
    exact ⟨F,sub,w,m.2.2.2⟩
  obtain ⟨C,hc⟩ := first a win even
  obtain ⟨u,v,E,_,he,_,ne,one,far⟩ :=
    force_terminal_pair tree surv (show S univ C from ⟨hc,tree.basic.2⟩)
  obtain ⟨_,_,rfl,test⟩ := he.1.visible win
  exact a.terminal test ne one far

/-- The usual quota-two proportional test at a real factor. All points
are allowed sites. The update budget counts one opening per swap. -/
def FairRule (d : Metric X) (A : ℝ) (k : ℕ) (P : Rule X) : Prop :=
  ∀ N l, History k N l → (P N l).card = k ∧
    (∀ G ⊆ N, 2 ≤ G.card → ∀ y : X,
      ∃ i ∈ G, ∃ c ∈ P N l, (d.d i c : ℝ) ≤ A * d.d i y) ∧
    ∀ E, Swap N E → (P E (N :: l) \ P N l).card ≤ 1

theorem FairRule.weak {d : Metric X} {A : ℝ} {k r : ℕ} {P : Rule X}
    (a : FairRule d A k P) (hi : A ≤ r) : Wins d r k P := by
  intro N l h
  obtain ⟨cnt,test,step⟩ := a N l h
  refine ⟨cnt,?_,step⟩
  intro u hu v hv ne
  have sub : ({u,v} : Finset X) ⊆ N := insert_subset hu (singleton_subset_iff.mpr hv)
  obtain ⟨i,hi',c,hc,g⟩ := test _ sub (by simp [ne]) u
  refine ⟨c,hc,?_⟩
  rcases mem_insert.mp hi' with rfl|h'
  · rw [d.self,Nat.cast_zero,mul_zero] at g
    left
    exact (show d.d i c ≤ 0 by exact_mod_cast g).trans (Nat.zero_le _)
  rw [mem_singleton.mp h',d.sym v u] at g
  right
  exact_mod_cast g.trans (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _))

theorem obstruction [Fintype X] [Fintype I] {r : ℕ} {d : Metric X}
    (tree : Tree d (r+1) (r+1) univ) (enough : Fintype.card X / 2 < Fintype.card I) :
    ∃ f : Metric (Site X I), ∀ P, ¬ Wins f r (quotaK X I) P := by
  let D := univ.sup (fun x => univ.sup (d.d x))
  let H := (r+1)*(D+(r+1))
  have hi : (r+1)*(r+1) ≤ H := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have b (x y) : (r+1)*d.d x y ≤ H := by
    apply Nat.mul_le_mul_left
    have h : d.d x y ≤ D := (le_sup (f := d.d x) (mem_univ y)).trans
      (le_sup (f := fun x => univ.sup (d.d x)) (mem_univ x))
    omega
  obtain ⟨f,eq⟩ := site_metric d I (by omega : 0 < r+1)
    ((Nat.le_mul_of_pos_left _ (by omega : 0 < r+1)).trans hi) b
  exact ⟨f,no_win ⟨eq,Nat.lt_succ_self _,hi⟩ tree enough⟩

/-- No finite uniform factor is possible with one exchange. In fact for
each proposed factor every sufficiently large panel size has a counterexample.
The rule is given the whole ordered history of populations. -/
theorem replacement_failure (A : ℝ) :
    ∃ K : ℕ, 0 < K ∧ ∀ k : ℕ, K ≤ k →
      ∃ (Y : Type) (_ : Finite Y) (d : Metric Y), ∀ P, ¬ FairRule d A k P := by
  obtain ⟨r,hr⟩ := exists_nat_gt A
  obtain ⟨n,d,tree⟩ := targets (r+1) (r+1)
  refine ⟨n+1,by omega,?_⟩
  intro k hk
  let I := Fin (k-n/2)
  have eq : quotaK (Fin n) I = k := by
    simp only [quotaK,I,Fintype.card_fin]
    omega
  have enough : Fintype.card (Fin n)/2 < Fintype.card I := by
    simp only [I,Fintype.card_fin]
    omega
  obtain ⟨f,bad⟩ := obstruction tree enough
  rw [eq] at bad
  exact ⟨Site (Fin n) I,inferInstance,f,fun P w => bad P (w.weak hr.le)⟩

end ReplacementPF.Nested

#print axioms ReplacementPF.Nested.no_win
#print axioms ReplacementPF.Nested.FairRule
#print axioms ReplacementPF.Nested.FairRule.weak
#print axioms ReplacementPF.Nested.obstruction
#print axioms ReplacementPF.Nested.replacement_failure
