import BurnBase
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The affine Steiner quasigroup of a finite dimensional space over F: its nonempty
subsystems are the cosets of subspaces, and a coset of W has rank dim W + 1. -/
namespace TripleBurn

variable {V : Type} [AddCommGroup V] [Module F V]

private theorem three (x : V) : x + x + x = 0 := by
  have h : ((1 + 1 + 1 : F)) • x = 0 := by
    rw [show (1 + 1 + 1 : F) = 0 from rfl, zero_smul]
  simpa only [add_smul, one_smul] using h

theorem affine_steiner : Steiner (affine (V := V)) where
  idem x := by
    calc affine x x = x - (x + x + x) := by unfold affine; abel
      _ = x := by rw [three, sub_zero]
  comm x y := by unfold affine; abel
  cancel x y := by unfold affine; abel

/-- The coset x + W, as a set. -/
def coset (x : V) (W : Submodule F V) : Set V := {y | y - x ∈ W}

theorem mem_coset {x y : V} {W : Submodule F V} : y ∈ coset x W ↔ y - x ∈ W := Iff.rfl

theorem self_mem_coset (x : V) (W : Submodule F V) : x ∈ coset x W := by
  rw [mem_coset, sub_self]; exact W.zero_mem

/-- Every coset is a subsystem. -/
theorem closed_coset (x : V) (W : Submodule F V) : Closed affine (coset x W) := by
  intro a ha b hb
  have e : affine a b - x = -(a - x) - (b - x) := by
    calc affine a b - x = -(a - x) - (b - x) - (x + x + x) := by unfold affine; abel
      _ = _ := by rw [three, sub_zero]
  rw [mem_coset, e]
  exact W.sub_mem (W.neg_mem ha) hb

/-- Every subsystem through x is a coset of a subspace. -/
theorem closed_eq_coset {C : Set V} (hC : Closed affine C) {x : V} (hx : x ∈ C) :
    ∃ W : Submodule F V, C = coset x W := by
  have hneg : ∀ v, x + v ∈ C → x + -v ∈ C := fun v hv => by
    have e : affine (x + v) x = x + -v := by
      calc affine (x + v) x = x + -v - (x + x + x) := by unfold affine; abel
        _ = _ := by rw [three, sub_zero]
    exact e ▸ hC _ hv _ hx
  have hadd : ∀ v w, x + v ∈ C → x + w ∈ C → x + (v + w) ∈ C := fun v w hv hw => by
    have e : affine (x + v) (x + w) = x + -(v + w) := by
      calc affine (x + v) (x + w) = x + -(v + w) - (x + x + x) := by unfold affine; abel
        _ = _ := by rw [three, sub_zero]
    have h := hneg _ (e ▸ hC _ hv _ hw)
    rwa [neg_neg] at h
  let S : AddSubgroup V :=
    { carrier := {v | x + v ∈ C}
      zero_mem' := by simpa using hx
      add_mem' := fun {v w} hv hw => hadd v w hv hw
      neg_mem' := fun {v} hv => hneg v hv }
  refine ⟨AddSubgroup.toZModSubmodule 3 S, Set.ext fun y => ?_⟩
  change y ∈ C ↔ x + (y - x) ∈ C
  rw [add_sub_cancel]

variable [FiniteDimensional F V]

/-- A coset of W has generating rank dim W + 1. -/
theorem rank_coset (x : V) (W : Submodule F V) :
    Rank affine (coset x W) (Module.finrank F W + 1) := by
  classical
  constructor
  · let b := Module.finBasis F W
    refine ⟨insert x (Finset.univ.image fun i => x + (b i : V)), ?_, ?_, ?_⟩
    · refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      exact Finset.card_image_le.trans (by simp)
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hy
      rcases hy with rfl | ⟨i, -, rfl⟩
      · exact self_mem_coset _ _
      · rw [mem_coset, add_sub_cancel_left]; exact (b i).2
    · intro C hC hA
      obtain ⟨W', rfl⟩ := closed_eq_coset hC (hA (Finset.mem_coe.2 (Finset.mem_insert_self _ _)))
      have hb : ∀ i, (b i : V) ∈ W' := fun i => by
        have h := hA (Finset.mem_coe.2 (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem (fun i => x + (b i : V)) (Finset.mem_univ i))))
        rwa [mem_coset, add_sub_cancel_left] at h
      have hle : (⊤ : Submodule F W) ≤ W'.comap W.subtype := by
        rw [← b.span_eq, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hb i
      intro y hy
      exact hle (Submodule.mem_top (x := (⟨y - x, hy⟩ : W)))
  · intro A hA
    have hne : A.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact hA.2 ∅ (fun _ h => h.elim) (by simp) (self_mem_coset x W)
    obtain ⟨a, ha⟩ := hne
    let T : Finset V := (A.erase a).image fun y => y - a
    have hsub : coset x W ⊆ coset a (Submodule.span F (T : Set V)) := by
      refine hA.2 _ (closed_coset _ _) fun y hy => ?_
      rcases eq_or_ne y a with rfl | hya
      · exact self_mem_coset _ _
      · exact Submodule.subset_span (Finset.mem_coe.2
          (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hya, hy⟩)))
    have hle : W ≤ Submodule.span F (T : Set V) := fun w hw => by
      have h : a + w ∈ coset x W := by
        have e : a + w - x = (a - x) + w := by abel
        rw [mem_coset, e]
        exact W.add_mem (hA.1 ha) hw
      have h' := hsub h
      rwa [mem_coset, add_sub_cancel_left] at h'
    calc Module.finrank F W + 1
        ≤ (A.erase a).card + 1 := Nat.succ_le_succ
          ((Submodule.finrank_mono hle).trans
            ((finrank_span_finset_le_card T).trans Finset.card_image_le))
      _ = A.card := Finset.card_erase_add_one ha

theorem ncard_coset (x : V) (W : Submodule F V) :
    (coset x W).ncard = 3 ^ Module.finrank F W := by
  have e : coset x W = (fun v => x + v) '' (W : Set V) := by
    ext y
    constructor
    · exact fun hy => ⟨y - x, hy, add_sub_cancel _ _⟩
    · rintro ⟨v, hv, rfl⟩
      rw [mem_coset, add_sub_cancel_left]; exact hv
  rw [e, Set.ncard_image_of_injective _ (add_right_injective x), ← Nat.card_coe_set_eq]
  exact (Module.natCard_eq_pow_finrank (K := F) (V := W)).trans (by rw [Nat.card_zmod])

theorem affine_rank : Rank (affine (V := V)) Set.univ (Module.finrank F V + 1) := by
  have h := rank_coset (0 : V) ⊤
  rwa [finrank_top, show coset (0 : V) ⊤ = Set.univ from
    Set.eq_univ_of_forall fun v => (Submodule.mem_top : v - 0 ∈ (⊤ : Submodule F V))] at h

theorem affine_max {U : Set V} (hd : 3 ≤ Module.finrank F V) (hp : MaxProper affine U) :
    Rank affine U (Module.finrank F V) ∧ 3 < U.ncard := by
  obtain ⟨hU, hne, hmax⟩ := hp
  have hbot : (⊥ : Submodule F V) ≠ ⊤ := fun h => by
    have h' := congrArg (fun W : Submodule F V => Module.finrank F W) h
    simp only [finrank_bot, finrank_top] at h'
    omega
  have huniv : ∀ (x : V) (W : Submodule F V), coset x W = Set.univ → W = ⊤ := fun x W h => by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have hv : x + v ∈ coset x W := h ▸ Set.mem_univ _
    rwa [mem_coset, add_sub_cancel_left] at hv
  have hUne : U.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    have h := hmax (coset 0 ⊥) (closed_coset _ _) (Set.empty_subset _)
      fun h => hbot (huniv _ _ h)
    exact (h ▸ self_mem_coset (0 : V) ⊥ : (0 : V) ∈ (∅ : Set V))
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨W, rfl⟩ := closed_eq_coset hU hx
  have hW : W ≠ ⊤ := by
    rintro rfl
    exact hne (Set.eq_univ_of_forall fun v =>
      (Submodule.mem_top : v - x ∈ (⊤ : Submodule F V)))
  obtain ⟨v, -, hv⟩ := IsConcreteLE.exists_of_lt hW.lt_top
  have hsup : W ⊔ Submodule.span F {v} = ⊤ := by
    by_contra h
    have h' := hmax (coset x (W ⊔ Submodule.span F {v})) (closed_coset _ _)
      (fun y hy => (le_sup_left : W ≤ W ⊔ Submodule.span F {v}) hy)
      fun e => h (huniv _ _ e)
    have hvm : x + v ∈ coset x (W ⊔ Submodule.span F {v}) := by
      rw [mem_coset, add_sub_cancel_left]
      exact (le_sup_right : Submodule.span F {v} ≤ _) (Submodule.mem_span_singleton_self v)
    rw [h', mem_coset, add_sub_cancel_left] at hvm
    exact hv hvm
  have h1 := Submodule.finrank_add_le_finrank_add_finrank W (Submodule.span F {v})
  rw [hsup, finrank_top] at h1
  have h2 : Module.finrank F (Submodule.span F {v}) ≤ 1 := by
    have h := finrank_span_finset_le_card (R := F) ({v} : Finset V)
    rwa [Finset.coe_singleton, Finset.card_singleton, Set.finrank] at h
  have h3 := Submodule.finrank_lt hW
  have hdim : Module.finrank F W + 1 = Module.finrank F V := by omega
  refine ⟨hdim ▸ rank_coset x W, ?_⟩
  rw [ncard_coset]
  calc 3 < 3 ^ 2 := by norm_num
    _ ≤ 3 ^ Module.finrank F W := Nat.pow_le_pow_right (by norm_num) (by omega)

end TripleBurn

#print axioms TripleBurn.affine_steiner
#print axioms TripleBurn.coset
#print axioms TripleBurn.mem_coset
#print axioms TripleBurn.self_mem_coset
#print axioms TripleBurn.closed_coset
#print axioms TripleBurn.closed_eq_coset
#print axioms TripleBurn.rank_coset
#print axioms TripleBurn.ncard_coset
#print axioms TripleBurn.affine_rank
#print axioms TripleBurn.affine_max
