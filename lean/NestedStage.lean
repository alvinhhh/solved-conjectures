import NestedBudget

/-! Deterministic covering of the large subsets by smaller copies. -/
noncomputable section
namespace ReplacementPF.Nested
open Finset
open scoped Classical

variable {X Y I : Type} {L R j q D t m : ℕ}


def span (D R : ℕ) := D+2*R+1
def amount (q D R : ℕ) := 8*q*degree q ^ span D R

variable [Fintype X]

structure Stage (X : Type) [Fintype X] (R j q D t : ℕ) where
  metric : Metric X
  left : Finset (Finset X)
  large : Large left
  bound : ∀ x y, metric.d x y ≤ span D R
  controlled : ∃ w n, Steps metric (span D R) w ∧ Ledger q t w n
  done : ∀ U : Finset X, Fintype.card X ≤ U.card*2 → U ∉ left →
    ∃ B ⊆ U, Tree metric R j B ∧ Bound metric D B ∧ B.card = q

def discrete (X : Type) (l : ℕ) (pos : 0 < l) : Metric X where
  d x y := if x = y then 0 else l
  self _ := ite_eq_left rfl
  pos := by intro x y ne; rw [ite_eq_right ne]; exact pos
  sym := by intro x y; simp [eq_comm]
  tri := by
    intro x y z
    by_cases e : x = y
    · subst y; simp
    rw [ite_eq_right e]
    split <;> omega

theorem Stage.start (R j q D : ℕ) (mx : 0 < Fintype.card X) :
    ∃ s : Stage X R j q D 0, s.left.card < 2^Fintype.card X := by
  let F := (univ : Finset X).powerset.filter (fun U => Fintype.card X ≤ U.card*2)
  let d := discrete X (span D R) (by unfold span; omega)
  have control : Steps d (span D R) (fun x => {x}) := by
    refine ⟨fun x => mem_singleton_self _,?_⟩
    intro x y pos sm
    simp only [d,discrete] at pos sm
    by_cases h : x = y <;> simp [h] at pos sm
  have cost : Ledger q 0 (fun x : X => {x}) (fun _ => 0) := by
    constructor <;> simp
  let st : Stage X R j q D 0 :=
    ⟨d,F,fun _ h => (mem_filter.mp h).2,fun x y => by simp only [d,discrete]; split <;> omega,
      ⟨_,_,control,cost⟩,fun U card h => (h (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ U),card⟩)).elim⟩
  refine ⟨st,?_⟩
  change F.card < _
  have sub : F ⊂ (univ : Finset X).powerset := by
    refine ⟨filter_subset _ _,fun z => ?_⟩
    have bad := (mem_filter.mp (z (mem_powerset.mpr (empty_subset _)))).2
    simp at bad
    omega
  simpa only [card_powerset,card_univ] using card_lt_card sub

theorem Stage.advance [Fintype I] (e : Metric I) (hc : Fintype.card I = q)
    (pos : 0 < q) (eb : ∀ i j, e.d i j ≤ D) (tree : Tree e R j univ)
    (mx : Fintype.card X = amount q D R)
    (s : Stage X R j q D t) (time : t < total (Fintype.card X) q) :
    ∃ z : Stage X R j q D (t+1), s.left.card + 4^q*z.left.card ≤ 4^q*s.left.card := by
  obtain ⟨w,n,step,budget⟩ := s.controlled
  by_cases ne : s.left.Nonempty
  · have room : 8*q*degree q ^ span D R ≤ Fintype.card X := mx.ge
    have dd : 0 < degree q := by unfold degree; omega
    have xp : 0 < Fintype.card X := lt_of_lt_of_le (by positivity) room
    have lp : 0 < span D R := by unfold span; omega
    obtain ⟨A,card,chosen,far,hits⟩ := assemble step budget.cap lp dd xp room _
      (budget.few pos time.le) ne s.large q le_rfl
    have ok (x : X) (hx : x ∈ A) : n x < limit q :=
      lt_of_not_ge (fun hn => chosen x hx (mem_filter.mpr ⟨mem_univ _,hn⟩))
    let eq : I ≃ ↥A := Fintype.equivOfCardEq (by rw [hc,Fintype.card_coe,card])
    let a := fun i => (eq i).val
    have am (i) : a i ∈ A := (eq i).property
    have ai : Function.Injective a := fun _ _ h => eq.injective (Subtype.ext h)
    have all : univ.image a = A := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact am i
      rw [card_image_of_injective _ ai,card_univ,card,hc]
    have sp : Spread s.metric e a D R :=
      ⟨fun i j ij => far _ (am i) _ (am j) (fun h => ij (ai h)),eb⟩
    obtain ⟨f,g⟩ := join_exists _ _ _ sp.le
    let F := s.left.filter (fun U => ¬ A ⊆ U)
    let z : Stage X R j q D (t+1) := by
      refine ⟨f,F,fun _ h => s.large _ (mem_filter.mp h).1,
        fun x y => (g.old x y).trans (s.bound x y),
        ⟨_,_,step.grow g am,budget.next card ok⟩,?_⟩
      intro U big hu
      by_cases sub : A ⊆ U
      · exact ⟨_,sub,all ▸ g.copy sp tree,all ▸ g.small sp univ,card⟩
      obtain ⟨B,bs,k,hb,bq⟩ := s.done _ big (fun l => hu (mem_filter.mpr ⟨l,sub⟩))
      exact ⟨B,bs,g.keep sp hb k,fun x hx y hy => (g.old x y).trans (hb x hx y hy),bq⟩
    refine ⟨z,?_⟩
    change s.left.card + 4^q*F.card ≤ _
    have h : (s.left.filter (fun U => A ⊆ U)).card + F.card = s.left.card :=
      card_filter_add_card_filter_not _
    exact (Nat.add_le_add_right hits _).trans_eq (by rw [← mul_add,h])
  have ledger : Ledger q (t+1) w n := ⟨budget.sum.trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _)),budget.top,budget.cost⟩
  refine ⟨⟨s.metric,s.left,s.large,s.bound,⟨_,_,step,ledger⟩,s.done⟩,?_⟩
  change s.left.card + 4^q*s.left.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp ne]
  simp

end ReplacementPF.Nested

#print axioms ReplacementPF.Nested.span
#print axioms ReplacementPF.Nested.amount
#print axioms ReplacementPF.Nested.Stage
#print axioms ReplacementPF.Nested.discrete
#print axioms ReplacementPF.Nested.Stage.start
#print axioms ReplacementPF.Nested.Stage.advance
