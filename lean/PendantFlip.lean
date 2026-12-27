import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
A two-colouring is a symmetric Boolean function. The diagonal is irrelevant.
We separate an incidence statement about labelled sets from the graph argument.
-/

namespace PendantFlip

open Finset

variable {α : Type*}

/-- The strict-row incidence statement for exactly L rows. Labels need not
have different rows. The ground set may have fewer than 2L - 2 points. -/
def StrictRows (α : Type*) (L : ℕ) : Prop :=
  ∀ (R D : Finset α) (row : α → Finset α),
    R.card = L → D.card ≤ 2 * (L - 1) →
    (∀ z ∈ R, row z ⊆ D ∧ L ≤ (row z).card) →
    ∃ x y : Fin L → α, Function.Injective x ∧ Function.Injective y ∧
      (∀ i, x i ∈ R) ∧ ∀ i, y i ∈ row (x i) ∧ y i ∈ row (x (finRotate L i))

/-- Points of S joined to x in colour c. We use this on sets excluding x. -/
def neighbours (χ : α → α → Bool) (c : Bool) (x : α) (S : Finset α) : Finset α :=
  S.filter fun y => χ x y = c

private theorem partition_card (χ : α → α → Bool) (c : Bool) (x : α) (S : Finset α) :
    (neighbours χ c x S).card + (neighbours χ (!c) x S).card = S.card := by
  have heq : (S.filter fun y => ¬ χ x y = c) = (S.filter fun y => χ x y = !c) := by
    apply filter_congr
    intro y _
    cases c <;> cases χ x y <;> decide
  unfold neighbours
  rw [← heq]
  exact card_filter_add_card_filter_not _

variable [DecidableEq α]

/-- A simple monochromatic cycle with support C in cyclic order
x₀, y₀, x₁, y₁, …, x_{L-1}, y_{L-1}. The last edge goes back to x₀. -/
def Cycle (χ : α → α → Bool) (c : Bool) (L : ℕ) (C : Finset α) : Prop :=
  2 ≤ L ∧ ∃ x y : Fin L → α, Function.Injective x ∧ Function.Injective y ∧
    Disjoint (univ.image x) (univ.image y) ∧ C = univ.image x ∪ univ.image y ∧
    ∀ i, χ (x i) (y i) = c ∧ χ (y i) (x (finRotate L i)) = c

/-- A non-induced cycle with k distinct leaves of its colour at one centre. -/
def HasPendant (χ : α → α → Bool) (V : Finset α) (L k : ℕ) : Prop :=
  ∃ c C, C ⊆ V ∧ Cycle χ c L C ∧ ∃ x ∈ C, ∃ T ⊆ V \ C,
    T.card = k ∧ ∀ y ∈ T, χ x y = c

variable {χ : α → α → Bool} {V C R : Finset α} {L k : ℕ} {c : Bool}

theorem Cycle.card (h : Cycle χ c L C) : C.card = 2 * L := by
  obtain ⟨_, x, y, hx, hy, hd, hC, _⟩ := h
  rw [hC, card_union_of_disjoint hd, card_image_of_injective _ hx,
      card_image_of_injective _ hy, card_fin, Nat.two_mul]

omit [DecidableEq α] in
private theorem choose_leaves {x : α} {S : Finset α}
    (h : k ≤ (neighbours χ c x S).card) :
    ∃ T ⊆ S, T.card = k ∧ ∀ y ∈ T, χ x y = c := by
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq h
  exact ⟨T, fun _ hy => (mem_filter.mp (hT hy)).1, ht,
    fun _ hy => (mem_filter.mp (hT hy)).2⟩

/-- For every cycle vertex the opposite-colour exterior row is strict.
The same-colour bound follows by extracting an actual set of k leaves. -/
theorem exterior_rows (hV : V.card = 3 * L + k - 1) (hno : ¬ HasPendant χ V L k)
    (hC : C ⊆ V) (hcy : Cycle χ c L C) :
    (V \ C).card = L + k - 1 ∧ ∀ x ∈ C,
      (neighbours χ c x (V \ C)).card < k ∧ L ≤ (neighbours χ (!c) x (V \ C)).card := by
  have hsize : (V \ C).card = L + k - 1 := by
    rw [card_sdiff_of_subset hC, hV, hcy.card]
    omega
  refine ⟨hsize, ?_⟩
  intro x hx
  have hsmall : (neighbours χ c x (V \ C)).card < k := by
    apply Nat.lt_of_not_ge
    intro h
    exact hno ⟨c, C, hC, hcy, x, hx, choose_leaves h⟩
  have hsum := partition_card χ c x (V \ C)
  exact ⟨hsmall, by omega⟩

/-- Prescribe exactly L vertices of a cycle as its intersection with a new
opposite-colour cycle. The incidence hypothesis supplies only representatives. -/
theorem flip (hsym : ∀ x y, χ x y = χ y x) (hV : V.card = 3 * L + k - 1)
    (hk : 1 ≤ k) (hlt : k < L) (hrows : StrictRows α L)
    (hno : ¬ HasPendant χ V L k) (hC : C ⊆ V) (hcy : Cycle χ c L C)
    (hR : R ⊆ C) (hsize : R.card = L) :
    ∃ C' ⊆ V, Cycle χ (!c) L C' ∧ C' ∩ C = R := by
  obtain ⟨hD, hdeg⟩ := exterior_rows hV hno hC hcy
  obtain ⟨x, y, hx, hy, hxR, hinc⟩ :=
    hrows R (V \ C) (fun z => neighbours χ (!c) z (V \ C)) hsize (by omega)
      (fun z hz => ⟨filter_subset _ _, (hdeg z (hR hz)).2⟩)
  have hlabels : univ.image x = R := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => hxR i)
    rw [hsize, card_image_of_injective _ hx, card_fin]
  have hpoints : univ.image y ⊆ V \ C :=
    image_subset_iff.mpr fun i _ => (mem_filter.mp (hinc i).1).1
  have hdis : Disjoint (univ.image x) (univ.image y) := by
    rw [hlabels]
    exact disjoint_left.mpr fun _ hz hw => (mem_sdiff.mp (hpoints hw)).2 (hR hz)
  refine ⟨R ∪ univ.image y, union_subset (hR.trans hC) (hpoints.trans sdiff_subset), ?_, ?_⟩
  · refine ⟨by omega, x, y, hx, hy, hdis, by rw [hlabels], ?_⟩
    intro i
    exact ⟨(mem_filter.mp (hinc i).1).2, (hsym _ _).trans (mem_filter.mp (hinc i).2).2⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨hu, hc⟩ := mem_inter.mp hz
      rcases mem_union.mp hu with hr | hp
      · exact hr
      · exact ((mem_sdiff.mp (hpoints hp)).2 hc).elim
    · exact fun hz => mem_inter.mpr ⟨mem_union_left _ hz, hR hz⟩

/-- Among the other vertices of C, k are joined to x in one colour. -/
private theorem star_in_cycle {x : α} (hcy : Cycle χ c L C) (hx : x ∈ C)
    (hlt : k < L) :
    ∃ b T, T ⊆ C.erase x ∧ T.card = k ∧ ∀ y ∈ T, χ x y = b := by
  by_cases h : k ≤ (neighbours χ c x (C.erase x)).card
  · exact ⟨c, choose_leaves h⟩
  · have hsum := partition_card χ c x (C.erase x)
    rw [card_erase_of_mem hx, hcy.card] at hsum
    exact ⟨!c, choose_leaves (by omega)⟩

/-- A single ordinary cycle suffices. If needed, first flip while retaining
the star. Then flip retaining its centre and excluding all its leaves. -/
theorem pendant_of_cycle (hsym : ∀ x y, χ x y = χ y x) (hV : V.card = 3 * L + k - 1)
    (hk : 1 ≤ k) (hlt : k < L) (hrows : StrictRows α L)
    (hC : C ⊆ V) (hcy : Cycle χ c L C) : HasPendant χ V L k := by
  by_contra hno
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < C.card by rw [hcy.card]; omega)
  obtain ⟨b, T, hT, ht, hcol⟩ := star_in_cycle hcy hx hlt
  have hTC := hT.trans (erase_subset x C)
  have hxT : x ∉ T := fun h => notMem_erase x C (hT h)
  have hmid : ∃ M ⊆ V, Cycle χ (!b) L M ∧ x ∈ M ∧ T ⊆ M := by
    by_cases hbc : b = c
    · subst b
      have hstart : (insert x T).card ≤ L := by rw [card_insert_of_notMem hxT, ht]; omega
      obtain ⟨R, hkeep, hRC, hr⟩ := exists_subsuperset_card_eq (insert_subset hx hTC)
        hstart (by rw [hcy.card]; omega)
      obtain ⟨M, hMV, hm, hinter⟩ := flip hsym hV hk hlt hrows hno hC hcy hRC hr
      have hRM : R ⊆ M := by rw [← hinter]; exact inter_subset_left
      have hkeep' := hkeep.trans hRM
      exact ⟨M, hMV, hm, hkeep' (mem_insert_self _ _), (subset_insert _ _).trans hkeep'⟩
    · have hop : (!b) = c := by cases b <;> cases c <;> first | rfl | contradiction
      rw [hop]
      exact ⟨C, hC, hcy, hx, hTC⟩
  obtain ⟨M, hMV, hm, hxM, hTM⟩ := hmid
  have hroom : L ≤ (M \ T).card := by rw [card_sdiff_of_subset hTM, hm.card, ht]; omega
  have hcentre : ({x} : Finset α) ⊆ M \ T :=
    singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hxM, hxT⟩)
  obtain ⟨R, hxR, havoid, hr⟩ := exists_subsuperset_card_eq hcentre
    (by rw [card_singleton]; omega) hroom
  obtain ⟨F, hFV, hf, hinter⟩ := flip hsym hV hk hlt hrows hno hMV hm
    (havoid.trans sdiff_subset) hr
  have hxF : x ∈ F := by
    have h : x ∈ R := singleton_subset_iff.mp hxR
    rw [← hinter] at h
    exact (mem_inter.mp h).1
  have hleaves : T ⊆ V \ F := by
    intro y hy
    refine mem_sdiff.mpr ⟨hMV (hTM hy), ?_⟩
    intro hyF
    have hyR : y ∈ R := by rw [← hinter]; exact mem_inter.mpr ⟨hyF, hTM hy⟩
    exact (mem_sdiff.mp (havoid hyR)).2 hy
  have hfinal : Cycle χ b L F := by simpa only [Bool.not_not] using hf
  exact hno ⟨b, F, hFV, hfinal, x, hxF, T, hleaves, ht, hcol⟩

/-- Upper bound from ordinary even-cycle existence on each (3L - 1)-subset
and the strict-row incidence statement. -/
theorem small_k_upper (hsym : ∀ x y, χ x y = χ y x) (hV : V.card = 3 * L + k - 1)
    (hk : 1 ≤ k) (hlt : k < L) (hrows : StrictRows α L)
    (hOrd : ∀ S ⊆ V, S.card = 3 * L - 1 → ∃ c C, C ⊆ S ∧ Cycle χ c L C) :
    HasPendant χ V L k := by
  obtain ⟨S, hS, hs⟩ := exists_subset_card_eq (show 3 * L - 1 ≤ V.card by omega)
  obtain ⟨c, C, hC, hcy⟩ := hOrd S hS hs
  exact pendant_of_cycle hsym hV hk hlt hrows (hC.trans hS) hcy

#print axioms PendantFlip.Cycle.card
#print axioms PendantFlip.exterior_rows
#print axioms PendantFlip.flip
#print axioms PendantFlip.pendant_of_cycle
#print axioms PendantFlip.small_k_upper

end PendantFlip
