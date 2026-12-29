import RankSupport
import RankEnds

/-! Each swap is a literal replacement on the same candidate set. The
proportionality threshold is αℓq, with equality included. -/
set_option autoImplicit false

noncomputable section
namespace RankElection
open scoped Classical
open RankCuts Finset

variable {V C : Type} [Fintype C]

def ApproxPlus (P : Profile V C) (q : ℕ) (α : ℝ) (W : Finset C) : Prop :=
  ∀ (r ℓ : ℕ) (S : Finset V) (x : C), 1 ≤ ℓ → α * ℓ * q ≤ (S.card : ℝ) →
    x ∉ W → (∀ v ∈ S, Top P v r x) → ℓ ≤ (voices P W S r).card

def PlusPath [DecidableEq C] (P : Profile V C) (k q : ℕ) (α : ℝ) :
    Finset C → Finset C → Prop :=
  Relation.ReflTransGen fun W T =>
    W.card = k ∧ T.card = k ∧ Swap W T ∧ ApproxPlus P q α W ∧ ApproxPlus P q α T

variable {P : Profile V C} {W T : Finset C} {q k : ℕ} {α : ℝ}

theorem approx_one : ApproxPlus P q 1 W ↔ PJR P q W := by
  unfold ApproxPlus PJR
  simp only [one_mul, ← Nat.cast_mul, Nat.cast_le]

theorem ApproxPlus.jr (h : ApproxPlus P q α W) (hp : 0 < α) (hq : 0 < q) :
    JR P q α W := by
  intro r S x ht hu
  apply lt_of_not_ge
  intro hs
  have hl : 0 < (S.card : ℝ) :=
    (mul_pos hp (Nat.cast_pos.mpr hq)).trans_le hs
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.cast_pos.mp hl)
  have hx : x ∉ W := fun hc => hu v hv x hc (ht v hv)
  have hc := h r 1 S x le_rfl (by simpa using hs) hx ht
  obtain ⟨y,hy⟩ := card_pos.mp hc
  unfold voices at hy
  obtain ⟨hy',u,hu',huy⟩ := mem_filter.mp hy
  exact hu u hu' y hy' huy

theorem PlusPath.weak [DecidableEq C] (h : PlusPath P k q α W T) (hp : 0 < α)
    (hq : 0 < q) : Path P k q α W T := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail X Y _ e ih =>
    exact Relation.ReflTransGen.tail ih
      ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1.jr hp hq, e.2.2.2.2.jr hp hq⟩

theorem Layout.project_path {s : ℕ} {Q : Poll s} {A B : Finset (Name s)}
    (h : Layout Q) (hs : 1 ≤ s) (p : Path Q (seats s) (quota s) α A B) :
    CommitteeWalk s α category A B := by
  induction p with
  | refl => exact Relation.ReflTransGen.refl
  | @tail X Y _ e ih =>
    exact Relation.ReflTransGen.tail ih
      ⟨e.2.2.1,h.valid hs e.2.1 e.2.2.2.2⟩

theorem Layout.no_path {s : ℕ} {Q : Poll s}
    (h : Layout Q) (hs : 12 ≤ s) (ha : α ≤ ratio s) :
    ¬ Path Q (seats s) (quota s) α (rows s) (nexts s) := by
  intro p
  refine no_committee_walk hs ha ?_ (nexts_card s) ?_ (h.project_path (by omega) p)
  · intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    rfl
  · intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    rfl

end RankElection
