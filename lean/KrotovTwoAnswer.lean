import KrotovTileU
import KrotovTileV
import KrotovTwoGeneral
import KrotovTwoCard
import Mathlib.Data.Set.Card

/-!
# Rank under equivalence for both orientations of Krotov's Theorem 2

The columns may be any scalar covering of the indicated tile. In particular,
the result applies to every complete family of projective representatives.
-/

noncomputable section
open Classical Module

namespace KrotovTwo

universe u v w z

variable {F : Type u} {S : Type v} {J : Type w} {G : Type z} [Field F] [AddCommGroup S] [Module F S]

/-- Every nonzero point is a multiple of a column. -/
def Covers (F : Type*) [Field F] [Module F S] (T : Set S) (M : J → S) : Prop :=
  ∀ x ∈ T, x ≠ 0 → ∃ j : J, ∃ a : F, x = a • M j

/-- The nonzero multiples of columns enumerate the nonzero tile exactly once. -/
def Representatives (F : Type*) [Field F] [Module F S] (T : Set S) (M : J → S) : Prop :=
  Set.BijOn (fun z : J × F => z.2 • M z.1)
    (Set.univ ×ˢ ({0} : Set F)ᶜ) (T \ {0})

theorem Representatives.covers {T : Set S} {M : J → S}
    (h : Representatives F T M) : Covers F T M := by
  intro x hx hz
  obtain ⟨⟨j, a⟩, _, ha⟩ := h.2.2 ⟨hx, hz⟩
  exact ⟨j, a, ha.symm⟩

/-- One chosen nonzero point on each line meeting the tile gives literal
projective representatives. No cardinality, spanning or tiling assumption is needed. -/
theorem representatives_exist [Finite S] (T : Set S)
    (hT : ∀ (a : F) (x : S), x ∈ T → a • x ∈ T) :
    ∃ J : Type v, Nonempty (Fintype J) ∧ ∃ M : J → S, Representatives F T M := by
  let X := {P : Submodule F S | ∃ x ∈ T, x ≠ 0 ∧ F ∙ x = P}
  have hex (P : X) : ∃ x ∈ T, x ≠ 0 ∧ F ∙ x = P.val := P.property
  choose r hr hn hp using hex
  have hinj : Function.Injective r := by
    intro P Q he
    exact Subtype.ext (by rw [← hp P, ← hp Q, he])
  let := Finite.of_injective r hinj
  refine ⟨↥X, ⟨Fintype.ofFinite X⟩, r, ?_, ?_, ?_⟩
  · rintro ⟨P, c⟩ ⟨_, hc⟩
    exact ⟨hT c (r P) (hr P), smul_ne_zero (show c ≠ 0 from hc) (hn P)⟩
  · rintro ⟨P, c⟩ ⟨_, hc⟩ ⟨Q, d⟩ ⟨_, hd⟩ he
    change c • r P = d • r Q at he
    have gen (R : X) (a : F) (ha : a ≠ 0) : F ∙ (a • r R) = R.val :=
      (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha) _).trans (hp R)
    have heq : P = Q := Subtype.ext (by rw [← gen P c hc, ← gen Q d hd, he])
    subst Q
    exact Prod.ext rfl (smul_left_injective F (hn P) he)
  · rintro x ⟨hx, hz⟩
    let P : X := ⟨F ∙ x, x, hx, hz, rfl⟩
    have hm : x ∈ F ∙ r P := by rw [hp]; exact Submodule.mem_span_singleton_self x
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    have hc0 : c ≠ 0 := by
      intro he
      exact hz (show x = 0 by rw [← hc, he, zero_smul])
    exact ⟨(P, c), ⟨Set.mem_univ _, hc0⟩, hc⟩

theorem Representatives.card [Finite S] [Fintype F] [Fintype J]
    {T : Set S} {M : J → S} (h : Representatives F T M) (hz : 0 ∈ T) :
    Fintype.card J * (Fintype.card F - 1) = T.ncard - 1 := by
  have hn := Set.BijOn.ncard_eq h
  rw [Set.ncard_prod, Set.ncard_univ, Set.ncard_compl, Set.ncard_singleton,
    Set.ncard_sdiff_singleton_of_mem hz, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at hn
  exact hn

/-- Triviality of normalized checks is preserved by every coordinate and symbol
permutation, even when the symbol permutations move zero. -/
theorem no_checks_relabel [Fintype J] [AddCommGroup G] {M : J → S} {V : Set S}
    (hz : 0 ∈ V)
    (hC : ∀ f : J → F → G, Check M V f → ∀ j a, f j a = 0)
    (σ : Equiv.Perm J) (π : J → Equiv.Perm F) {f : J → F → G}
    (hf0 : ∀ j, f j 0 = 0)
    (hf : ∀ w ∈ relabel σ π '' code M V, total f w = 0) : ∀ j a, f j a = 0 := by
  let g : J → F → G := fun j a => f (σ j) (π j a) - f (σ j) (π j 0)
  have hsum (w : J → F) :
      total g w = total f (relabel σ π w) - total f (relabel σ π 0) := by
    have he (w : J → F) : (∑ j, f (σ j) (π j (w j))) = total f (relabel σ π w) := by
      exact Fintype.sum_equiv σ _ _ (by intro j; simp [relabel])
    simpa only [total, g, Finset.sum_sub_distrib, Pi.zero_apply] using
      congrArg₂ (· - ·) (he w) (he 0)
  have hzcode : (0 : J → F) ∈ code M V := by simpa [code] using hz
  have hg : Check M V g := by
    refine ⟨fun _ => sub_self _, ?_⟩
    intro w hw
    rw [hsum, hf _ ⟨w, hw, rfl⟩, hf _ ⟨0, hzcode, rfl⟩, sub_self]
  have hall := hC g hg
  intro k a
  obtain ⟨j, rfl⟩ := σ.surjective k
  have hconst (b : F) : f (σ j) (π j b) = f (σ j) (π j 0) :=
    sub_eq_zero.mp (hall j b)
  have hzero := hconst ((π j).symm 0)
  simp only [Equiv.apply_symm_apply, hf0] at hzero
  calc
    f (σ j) a = f (σ j) (π j 0) := by simpa using hconst ((π j).symm a)
    _ = 0 := hzero.symm

variable [Fintype F] [Fintype J] [AddCommGroup G] {m : ℕ}
variable {M : J → (Fin m → F) × (Fin m → F)}

/-- Columns from U, syndromes in V. -/
theorem no_checks_U (hq : 4 ≤ Fintype.card F) (hm : 5 ≤ m)
    (hM : Covers F (tileU F m) M) {f : J → F → G}
    (hf : Check M (tileV F m) f) : ∀ j a, f j a = 0 :=
  no_checks (twoBlocks_tileU hq hm M hM) zero_mem_tileV
    (generates (span_tileV hq hm) smul_mem_tileV) hf

/-- Columns from V, syndromes in U. -/
theorem no_checks_V (hq : 4 ≤ Fintype.card F) (hm : 5 ≤ m)
    (hM : Covers F (tileV F m) M) {f : J → F → G}
    (hf : Check M (tileU F m) f) : ∀ j a, f j a = 0 :=
  no_checks (twoBlocks_tileV hq hm M hM) zero_mem_tileU
    (generates (span_tileU hq hm) smul_mem_tileU) hf

theorem no_checks_equiv_U (hq : 4 ≤ Fintype.card F) (hm : 5 ≤ m)
    (hM : Covers F (tileU F m) M) (σ : Equiv.Perm J) (π : J → Equiv.Perm F)
    {f : J → F → G} (hf0 : ∀ j, f j 0 = 0)
    (hf : ∀ w ∈ relabel σ π '' code M (tileV F m), total f w = 0) :
    ∀ j a, f j a = 0 :=
  no_checks_relabel zero_mem_tileV (fun _ => no_checks_U hq hm hM) σ π hf0 hf

theorem no_checks_equiv_V (hq : 4 ≤ Fintype.card F) (hm : 5 ≤ m)
    (hM : Covers F (tileV F m) M) (σ : Equiv.Perm J) (π : J → Equiv.Perm F)
    {f : J → F → G} (hf0 : ∀ j, f j 0 = 0)
    (hf : ∀ w ∈ relabel σ π '' code M (tileU F m), total f w = 0) :
    ∀ j a, f j a = 0 :=
  no_checks_relabel zero_mem_tileU (fun _ => no_checks_V hq hm hM) σ π hf0 hf

theorem full_rank_U (hq : 4 ≤ Fintype.card F) (hm : 5 ≤ m)
    (hM : Covers F (tileU F m) M) (σ : Equiv.Perm J) (π : J → Equiv.Perm F) :
    affineSpan F (relabel σ π '' code M (tileV F m)) = ⊤ :=
  full_rank (twoBlocks_tileU hq hm M hM) zero_mem_tileV
    (generates (span_tileV hq hm) smul_mem_tileV) σ π

theorem full_rank_V (hq : 4 ≤ Fintype.card F) (hm : 5 ≤ m)
    (hM : Covers F (tileV F m) M) (σ : Equiv.Perm J) (π : J → Equiv.Perm F) :
    affineSpan F (relabel σ π '' code M (tileU F m)) = ⊤ :=
  full_rank (twoBlocks_tileV hq hm M hM) zero_mem_tileU
    (generates (span_tileU hq hm) smul_mem_tileU) σ π

theorem rank_U (hq : 4 ≤ Fintype.card F) (hm : 5 ≤ m)
    (hM : Covers F (tileU F m) M) (σ : Equiv.Perm J) (π : J → Equiv.Perm F) :
    finrank F (affineSpan F (relabel σ π '' code M (tileV F m))).direction =
      Fintype.card J := by
  rw [full_rank_U hq hm hM σ π, AffineSubspace.direction_top, finrank_top,
    Module.finrank_pi]

theorem rank_V (hq : 4 ≤ Fintype.card F) (hm : 5 ≤ m)
    (hM : Covers F (tileV F m) M) (σ : Equiv.Perm J) (π : J → Equiv.Perm F) :
    finrank F (affineSpan F (relabel σ π '' code M (tileU F m))).direction =
      Fintype.card J := by
  rw [full_rank_V hq hm hM σ π, AffineSubspace.direction_top, finrank_top,
    Module.finrank_pi]

theorem Representatives.length_U (hM : Representatives F (tileU F m) M)
    (hm : 5 ≤ m) :
    Fintype.card J = (Fintype.card F ^ m - 1) / (Fintype.card F - 1) := by
  have hn := hM.card zero_mem_tileU
  rw [card_tileU hm, Nat.card_eq_fintype_card] at hn
  rw [← hn, Nat.mul_div_cancel _ (by
    have := Fintype.one_lt_card (α := F)
    omega)]

theorem Representatives.length_V (hM : Representatives F (tileV F m) M) :
    Fintype.card J = (Fintype.card F ^ m - 1) / (Fintype.card F - 1) := by
  have hn := hM.card zero_mem_tileV
  rw [card_tileV, Nat.card_eq_fintype_card] at hn
  rw [← hn, Nat.mul_div_cancel _ (by
    have := Fintype.one_lt_card (α := F)
    omega)]

end KrotovTwo
