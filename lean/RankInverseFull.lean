import RankInverseDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

noncomputable section
open Classical

namespace RankKernel

variable {F I J : Type*} [Field F] [Fintype F]

/-- Outside 0 and -1, equality would force every element to satisfy the same quadratic. -/
private lemma inverse_defect (hq : 4 < Fintype.card F) :
    ∃ a : F, 1 + a⁻¹ - (1 + a)⁻¹ ≠ 0 := by
  by_contra! h
  have quadratic (a : F) (ha : a ≠ 0) (hb : a ≠ -1) : (1 + a) * (1 + a) = a := by
    have hc : 1 + a ≠ 0 := fun he => hb (add_eq_zero_iff_neg_eq.mp he).symm
    have he := sub_eq_zero.mp (h a)
    field_simp at he
    rwa [add_comm a 1] at he
  have outside (u v : F) : ∃ a : F, a ≠ 0 ∧ a ≠ -1 ∧ a ≠ u ∧ a ≠ v := by
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := {0, -1, u, v}) (t := Finset.univ)
      (Finset.card_le_four.trans_lt (by simpa using hq))
    exact ⟨a, by simpa using ha⟩
  obtain ⟨x, hx, hx', _, _⟩ := outside 0 0
  obtain ⟨y, hy, hy', hyx, hys⟩ := outside x (-(1 + x))
  have hz : (y - x) * (1 + x + y) = 0 := by
    calc
      _ = ((1 + y) * (1 + y) - y) - ((1 + x) * (1 + x) - x) := by ring
      _ = 0 := by rw [quadratic y hy hy', quadratic x hx hx']; simp
  exact hys (add_eq_zero_iff_neg_eq.mp ((mul_eq_zero.mp hz).resolve_left
    (sub_ne_zero.mpr hyx))).symm

variable [Fintype I] [DecidableEq I]

private def active (J : Type*) (r : I → F) : ((I → F) ⊕ J) → F :=
  Pi.single (.inl r) 1

private def tailMap (I : Type*) : (J → F) →ₗ[F] (((I → F) ⊕ J) → F) where
  toFun y := Sum.elim 0 y
  map_add' _ _ := by funext k; cases k <;> simp
  map_smul' _ _ := by funext k; cases k <;> simp

private lemma pair_mem (P : (J → F) →ₗ[F] (I → F)) (r s : I → F) (y : J → F)
    (hy : P y = fun i => (r i - s i)⁻¹) :
    active J r - active J s + tailMap I y ∈ inverseCode P := by
  have hr (x : I → F) :
      ((active J r - active J s + tailMap I y) (.inl x))⁻¹ =
        (if x = r then 1 else 0) - (if x = s then 1 else 0) := by
    simp [active, tailMap, Pi.single_apply]
    split_ifs <;> simp
  constructor
  · unfold invSum
    simp_rw [hr]
    simp [Finset.sum_sub_distrib]
  · unfold moment
    simp_rw [hr, sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib]
    simpa [active, Pi.single_apply, tailMap] using hy

private lemma tails_mem (P : (J → F) →ₗ[F] (I → F))
    (D : Submodule F (((I → F) ⊕ J) → F)) (hD : inverseCode P ⊆ D)
    (a : F) (ha : 1 + a⁻¹ - (1 + a)⁻¹ ≠ 0) (y : J → F) :
    tailMap I y ∈ D := by
  let z : I → F := fun i => (P y i)⁻¹
  -- The three edges telescope in the active block.
  have h₁ := hD (pair_mem P (z + a • z) (a • z) y (by
    funext i
    simp [z]))
  have h₂ := hD (pair_mem P (a • z) 0 (a⁻¹ • y) (by
    funext i
    simp [z, mul_inv_rev, mul_comm]))
  have h₃ := hD (pair_mem P (z + a • z) 0 ((1 + a)⁻¹ • y) (by
    rw [show z + a • z = (1 + a) • z by rw [add_smul, one_smul]]
    funext i
    simp [z, mul_inv_rev, mul_comm]))
  apply (D.smul_mem_iff ha).mp
  rw [sub_smul, add_smul, one_smul]
  have ht := D.sub_mem (D.add_mem h₁ h₂) h₃
  rw [map_smul, map_smul] at ht
  convert ht using 1
  abel

private lemma triple_sum (r s t : I → F) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (a : F) (y : J → F) :
    invSum (active J r + a⁻¹ • active J s - (1 + a)⁻¹ • active J t + tailMap I y) = 0 := by
  have hr (x : I → F) :
      ((active J r + a⁻¹ • active J s - (1 + a)⁻¹ • active J t + tailMap I y) (.inl x))⁻¹ =
        (if x = r then 1 else 0) + (if x = s then a else 0) -
        (if x = t then 1 + a else 0) := by
    by_cases hx : x = r
    · subst x
      simp [active, tailMap, hrs, hrt]
    by_cases hs : x = s
    · subst x
      simp [active, tailMap, hx, hst]
    by_cases ht : x = t
    · subst x
      simp [active, tailMap, hx, hs]
    simp [active, tailMap, hx, hs, ht]
  unfold invSum
  simp_rw [hr]
  simp [Finset.sum_sub_distrib, Finset.sum_add_distrib]

private lemma active_mem [Nonempty I] (P : (J → F) →ₗ[F] (I → F)) (hp : Syndromes P)
    (D : Submodule F (((I → F) ⊕ J) → F)) (hD : inverseCode P ⊆ D)
    (a : F) (ha : 1 + a⁻¹ - (1 + a)⁻¹ ≠ 0) (r : I → F) : active J r ∈ D := by
  have ht := tails_mem P D hD a ha
  have diff (u v : I → F) : active J u - active J v ∈ D := by
    obtain ⟨y, ⟨hy, _⟩, _⟩ := hp 0 (fun i => (u i - v i)⁻¹)
    simpa only [add_sub_cancel_right] using D.sub_mem (hD (pair_mem P u v y hy)) (ht y)
  let s : I → F := fun _ => 1
  let t : I → F := fun _ => 1 + a
  let i := Classical.arbitrary I
  have h₀s : (0 : I → F) ≠ s := fun h => zero_ne_one (congrFun h i)
  have h₀t : (0 : I → F) ≠ t := by
    intro h
    have he : 1 + a = 0 := (congrFun h i).symm
    have he' : a = -1 := (add_eq_zero_iff_neg_eq.mp he).symm
    apply ha
    simp [he']
  have hst : s ≠ t := by
    intro h
    have he : 1 + a = 1 := (congrFun h i).symm
    have he' : a = 0 := add_left_cancel (he.trans (add_zero 1).symm)
    apply ha
    simp [he']
  -- The triple has reciprocal sum zero but nonzero ordinary sum.
  let w := active J (0 : I → F) + a⁻¹ • active J s - (1 + a)⁻¹ • active J t
  obtain ⟨y, ⟨hy, _⟩, _⟩ := hp 0 (fun k => (moment w k)⁻¹)
  have hw : w + tailMap I y ∈ inverseCode P := by
    refine ⟨triple_sum 0 s t h₀s h₀t hst a y, ?_⟩
    simpa [w, active, Pi.single_apply, tailMap, moment] using hy
  have hw' : w ∈ D := by
    simpa only [add_sub_cancel_right] using D.sub_mem (hD hw) (ht y)
  apply (D.smul_mem_iff ha).mp
  have h := D.add_mem (D.add_mem hw' (diff r 0))
    (D.sub_mem (D.smul_mem (a⁻¹) (diff r s)) (D.smul_mem ((1 + a)⁻¹) (diff r t)))
  convert h using 1
  dsimp only [w]
  rw [sub_smul, add_smul, one_smul, smul_sub, smul_sub]
  abel

theorem inverse_full [Nonempty I] [Fintype J] (P : (J → F) →ₗ[F] (I → F))
    (hp : Syndromes P) (hq : 4 < Fintype.card F) :
    affineSpan F (inverseCode P) = ⊤ := by
  have h₀ : (0 : ((I → F) ⊕ J) → F) ∈ inverseCode P := by
    simp [inverseCode, invSum, moment, ← Pi.zero_def]
  let D := (affineSpan F (inverseCode P)).direction
  have hb := mem_affineSpan F h₀
  have hD : inverseCode P ⊆ D := by
    intro w hw
    have h : w - 0 ∈ D := AffineSubspace.vsub_mem_direction (mem_affineSpan F hw) hb
    simpa using h
  obtain ⟨a, ha⟩ := inverse_defect hq
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨_, hb⟩).mp
  apply Submodule.eq_top_iff'.mpr
  intro w
  rw [← Finset.univ_sum_single w]
  apply D.sum_mem
  rintro (r | j) _
  · simpa [active, ← Pi.single_smul] using
      D.smul_mem (w (.inl r)) (active_mem P hp D hD a ha r)
  · have he : Pi.single (.inr j) (w (.inr j)) = tailMap I (Pi.single j (w (.inr j))) := by
      funext k
      cases k <;> simp [tailMap, Pi.single_apply]
    rw [he]
    exact tails_mem P D hD a ha _

end RankKernel
