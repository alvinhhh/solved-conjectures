import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

/-! Normalized points have coordinates (i,p i). Columns run left to right and rows
bottom to top. Labels and ranks start at zero. -/
namespace Grid
open scoped Classical
noncomputable section
abbrev Points (n : ℕ) := Equiv.Perm (Fin n)
abbrev Layout (w h n : ℕ) := (Fin w × Fin h) ≃ Fin n
variable {w h n : ℕ}
def Rows (A : Layout w h n) : Prop :=
  ∀ r, StrictMono (fun c => A (c,r))
def Cols (p : Points n) (A : Layout w h n) : Prop :=
  ∀ c, StrictMono (fun r => p (A (c,r)))
def Stable (p : Points n) (A : Layout w h n) : Prop := Rows A ∧ Cols p A
abbrev Placements (w h : ℕ) (p : Points n) := {A : Layout w h n // Stable p A}
def count (w h : ℕ) (p : Points n) := Fintype.card (Placements w h p)
def Maximal (w h : ℕ) (p : Points n) := ∀ q : Points n, count w h q ≤ count w h p
def Up (p : Points n) := ∀ i j : Fin n, i.val + 2 ≤ j.val → p i < p j
def Down (p : Points n) := ∀ i j : Fin n, i.val + 2 ≤ j.val → p j < p i
def Oriented (p : Points n) := Up p ∨ Down p
abbrev ident (n : ℕ) : Points n := Equiv.refl _

/-- A finite permutation preserving a region also preserves its complement. -/
lemma cut (σ : Points h) (P : Fin h → Prop) (hp : ∀ i, P i → P (σ i)) (i : Fin h) :
    P (σ i) ↔ P i := by
  refine ⟨fun hi => ?_, hp i⟩
  have hm : Set.MapsTo σ {x | P x} {x | P x} := fun {x} => hp x
  have hb := (Set.toFinite {x | P x}).injOn_iff_bijOn_of_mapsTo hm |>.mp σ.injective.injOn
  obtain ⟨j,hj,he⟩ := hb.2.2 hi
  exact σ.injective he ▸ (show P j from hj)

lemma crossing (σ : Points h) (i : Fin h) : ∃ j, j ≤ i ∧ i ≤ σ j := by
  by_contra hn
  have H (j : Fin h) (hj : j ≤ i) : σ j < i :=
    lt_of_not_ge (fun he => hn ⟨j,hj,he⟩)
  exact (lt_irrefl i) ((cut σ (· < i) (fun j hj => H j hj.le) i).mp (H i le_rfl))

def Shuffle (A B : Layout w h n) : Prop :=
  ∀ c, ∃ σ : Points h, ∀ r, A (c,r) = B (c,σ r)

lemma Shuffle.symm {A B : Layout w h n} (s : Shuffle A B) : Shuffle B A := by
  intro c
  obtain ⟨σ,e⟩ := s c
  exact ⟨σ.symm, fun r => by rw [e, σ.apply_symm_apply]⟩

lemma Shuffle.trans {A B C : Layout w h n} (s : Shuffle A B) (t : Shuffle B C) :
    Shuffle A C := by
  intro c
  obtain ⟨σ,e⟩ := s c
  obtain ⟨τ,f⟩ := t c
  exact ⟨σ.trans τ, fun r => (e r).trans (f _)⟩

lemma Shuffle.eq {A B : Layout w h n} {p : Points n} (s : Shuffle A B)
    (a : Cols p A) (b : Cols p B) : A = B := by
  apply Equiv.ext
  rintro ⟨c,r⟩
  obtain ⟨σ,e⟩ := s c
  have hm : Monotone σ := by
    intro i j hij
    apply (b c).le_iff_le.mp
    change p (B (c,σ i)) ≤ p (B (c,σ j))
    rw [← e, ← e]
    exact (a c).monotone hij
  rw [e, (Equiv.Perm.monotone_iff σ).mp hm]
  rfl

lemma sorted (p : Points n) (A : Layout w h n) : ∃ B, Shuffle B A ∧ Cols p B := by
  let σ (c : Fin w) := Tuple.sort (fun r => p (A (c,r)))
  let B : Layout w h n := (Equiv.prodCongrRight σ).trans A
  refine ⟨B, fun c => ⟨σ c,fun _ => rfl⟩, fun c => ?_⟩
  apply Monotone.strictMono_of_injective (Tuple.monotone_sort (fun r => p (A (c,r))))
  intro i j hij
  exact congrArg Prod.snd (B.injective (p.injective (show p (B (c,i)) = p (B (c,j)) from hij)))

lemma sorted_rows {A B : Layout w h n} (s : Shuffle B A) (a : Rows A)
    (b : Cols (ident n) B) : Rows B := by
  intro r c d hcd
  obtain ⟨σ,e⟩ := s c
  obtain ⟨τ,f⟩ := s d
  obtain ⟨j,hj,hk⟩ := crossing (τ.trans σ.symm) r
  have he : B (c,(τ.trans σ.symm) j) < B (d,j) := by
    rw [e, f, Equiv.trans_apply, σ.apply_symm_apply]
    exact a _ hcd
  exact lt_of_le_of_lt ((b c).monotone hk) (lt_of_lt_of_le he ((b d).monotone hj))

/-- The column sort injection of Theorem 6.2, with its column invariant. -/
lemma injection (w h : ℕ) (p : Points n) :
    ∃ f : Placements w h p → Placements w h (ident n),
      Function.Injective f ∧ ∀ A, Shuffle (f A).val A.val := by
  let B (A : Placements w h p) := (sorted (ident n) A.val).choose
  have sb (A : Placements w h p) : Shuffle (B A) A.val ∧ Cols (ident n) (B A) :=
    (sorted (ident n) A.val).choose_spec
  let f : Placements w h p → Placements w h (ident n) :=
    fun A => ⟨B A, sorted_rows (sb A).1 A.property.1 (sb A).2, (sb A).2⟩
  refine ⟨f, ?_, fun A => (sb A).1⟩
  intro A C he
  have e : B A = B C := congrArg Subtype.val he
  have s := (sb A).1
  rw [e] at s
  exact Subtype.ext ((s.symm.trans (sb C).1).eq A.property.2 C.property.2)

lemma upper (w h : ℕ) (p : Points n) : count w h p ≤ count w h (ident n) := by
  obtain ⟨f,hf,_⟩ := injection w h p
  exact Fintype.card_le_of_injective f hf

def Realizes (w h : ℕ) (p : Points n) :=
  ∀ A : Layout w h n, Stable (ident n) A → ∃ B, Stable p B ∧ Shuffle A B

theorem maximal_iff (w h : ℕ) (p : Points n) : Maximal w h p ↔ Realizes w h p := by
  obtain ⟨f,hf,s⟩ := injection w h p
  constructor
  · intro hm A ha
    have hb := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf, le_antisymm (upper w h p) (hm _)⟩
    obtain ⟨B,hB⟩ := hb.2 ⟨A,ha⟩
    have hs := s B
    rw [hB] at hs
    exact ⟨B.val,B.property,hs⟩
  · intro hr q
    have hf' : Function.Surjective f := by
      intro A
      obtain ⟨B,hB,hs⟩ := hr A.val A.property
      refine ⟨⟨B,hB⟩, Subtype.ext ?_⟩
      exact ((s ⟨B,hB⟩).trans hs.symm).eq (f _).property.2 A.property.2
    exact (upper w h q).trans (Fintype.card_le_of_surjective f hf')

/-- Match original row indices via the rows in the stable realization. -/
theorem matching {p : Points n} (m : Maximal w h p) {A : Layout w h n}
    (a : Stable (ident n) A) {c d : Fin w} (cd : c < d) :
    ∃ σ : Points h, (∀ i, A (c,i) < A (d,σ i)) ∧
      ∀ i j, p (A (c,i)) < p (A (c,j)) ↔ p (A (d,σ i)) < p (A (d,σ j)) := by
  obtain ⟨B,b,s⟩ := (maximal_iff w h p).mp m A a
  obtain ⟨τ,e⟩ := s c
  obtain ⟨υ,f⟩ := s d
  refine ⟨τ.trans υ.symm, fun i => ?_, fun i j => ?_⟩
  · rw [e, f, Equiv.trans_apply, υ.apply_symm_apply]
    exact b.1 _ cd
  · simp only [e, f, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact (b.2 c).lt_iff_lt.trans (b.2 d).lt_iff_lt.symm
end
end Grid
