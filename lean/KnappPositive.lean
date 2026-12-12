import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega


namespace Knapp
open Finset
variable {α : Type*} [DecidableEq α]

private def alternating (S : Finset α) (F : Finset α → Prop) [DecidablePred F]
    (k : ℕ) : ℤ := ∑ I ∈ S.powerset, if F I then (-1 : ℤ) ^ (k - I.card) else 0

private def bases (S : Finset α) (F : Finset α → Prop) [DecidablePred F]
    (k : ℕ) : ℤ := ∑ I ∈ S.powerset, if F I ∧ I.card = k then (1 : ℤ) else 0

private def gap (S : Finset α) (F : Finset α → Prop) [DecidablePred F]
    (k : ℕ) : ℤ := bases S F k - alternating S F k

private theorem extend_basis (S : Finset α) (F : Finset α → Prop) (k : ℕ)
    (hmax : ∀ X, X ⊆ S → F X → X.card ≤ k)
    (ha : ∀ X Y, X ⊆ S → Y ⊆ S → F X → F Y → Y.card < X.card →
      ∃ e ∈ X, e ∉ Y ∧ F (insert e Y))
    (hb : ∃ X, X ⊆ S ∧ F X ∧ X.card = k)
    (X : Finset α) (hXS : X ⊆ S) (hFX : F X) :
    ∃ Y, X ⊆ Y ∧ Y ⊆ S ∧ F Y ∧ Y.card = k := by
  classical
  let A := S.powerset.filter fun Y => F Y ∧ X ⊆ Y
  have hXA : X ∈ A := by simp [A, hXS, hFX]
  obtain ⟨Y, hYA, hYM⟩ := A.exists_max_image Finset.card ⟨X, hXA⟩
  have hYS : Y ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hYA).1
  have hFY : F Y := (Finset.mem_filter.mp hYA).2.1
  have hXY : X ⊆ Y := (Finset.mem_filter.mp hYA).2.2
  refine ⟨Y, hXY, hYS, hFY, ?_⟩
  have hYk := hmax Y hYS hFY
  by_contra hne
  obtain ⟨B, hBS, hFB, hBk⟩ := hb
  obtain ⟨e, heB, heY, hFeY⟩ := ha B Y hBS hYS hFB hFY (by omega)
  have heS := hBS heB
  have heYA : insert e Y ∈ A := by
    simp only [A, mem_filter, mem_powerset]
    exact ⟨insert_subset heS hYS, hFeY, hXY.trans (subset_insert e Y)⟩
  have hbad := hYM (insert e Y) heYA
  rw [card_insert_of_notMem heY] at hbad
  omega

private theorem sum_split (S : Finset α) (e : α) (he : e ∈ S)
    (f : Finset α → ℤ) :
    (∑ I ∈ S.powerset, f I) =
      (∑ I ∈ (S.erase e).powerset, f I) +
      ∑ I ∈ (S.erase e).powerset, f (insert e I) := by
  conv_lhs => rw [← insert_erase he]
  exact sum_powerset_insert (by simp : e ∉ S.erase e) f

omit [DecidableEq α] in
private theorem gap_zero_rank (S : Finset α) (F : Finset α → Prop)
    [DecidablePred F] (hmax : ∀ X, X ⊆ S → F X → X.card ≤ 0) :
    gap S F 0 = 0 := by
  unfold gap bases alternating
  have h : (∑ I ∈ S.powerset, if F I ∧ I.card = 0 then (1 : ℤ) else 0) =
      ∑ I ∈ S.powerset, if F I then (-1 : ℤ) ^ (0 - I.card) else 0 := by
    apply sum_congr rfl
    intro I hI
    by_cases hFI : F I
    · simp [hFI, Nat.eq_zero_of_le_zero (hmax I (mem_powerset.mp hI) hFI)]
    · simp [hFI]
  exact sub_eq_zero.mpr h

private theorem gap_split (S : Finset α) (F : Finset α → Prop)
    [DecidablePred F] (k : ℕ) (hk : 0 < k) (e : α) (he : e ∈ S) :
    gap S F k = gap (S.erase e) F k +
      gap (S.erase e) (fun I => F (insert e I)) (k - 1) := by
  unfold gap bases alternating
  rw [sum_split S e he (fun I => if F I ∧ I.card = k then (1 : ℤ) else 0),
    sum_split S e he (fun I => if F I then (-1 : ℤ) ^ (k - I.card) else 0)]
  have hbas : (∑ I ∈ (S.erase e).powerset,
      if F (insert e I) ∧ (insert e I).card = k then (1 : ℤ) else 0) =
      ∑ I ∈ (S.erase e).powerset,
        if F (insert e I) ∧ I.card = k - 1 then (1 : ℤ) else 0 := by
    apply sum_congr rfl
    intro I hI
    have heI : e ∉ I := fun h => (by simp : e ∉ S.erase e) (mem_powerset.mp hI h)
    rw [card_insert_of_notMem heI]
    have hcard : I.card + 1 = k ↔ I.card = k - 1 := by omega
    simp only [hcard]
  have halt : (∑ I ∈ (S.erase e).powerset,
      if F (insert e I) then (-1 : ℤ) ^ (k - (insert e I).card) else 0) =
      ∑ I ∈ (S.erase e).powerset,
        if F (insert e I) then (-1 : ℤ) ^ (k - 1 - I.card) else 0 := by
    apply sum_congr rfl
    intro I hI
    have heI : e ∉ I := fun h => (by simp : e ∉ S.erase e) (mem_powerset.mp hI h)
    rw [card_insert_of_notMem heI]
    have hsub : k - (I.card + 1) = k - 1 - I.card := by omega
    rw [hsub]
  rw [hbas, halt]
  ring

omit [DecidableEq α] in
private theorem bases_pos (S : Finset α) (F : Finset α → Prop)
    [DecidablePred F] (k : ℕ) (hb : ∃ X, X ⊆ S ∧ F X ∧ X.card = k) :
    0 < bases S F k := by
  obtain ⟨X, hXS, hFX, hXk⟩ := hb
  unfold bases
  apply sum_pos' (fun I _ => by split_ifs <;> norm_num)
  exact ⟨X, mem_powerset.mpr hXS, by simp [hFX, hXk]⟩

private theorem alternating_coloop (S : Finset α) (F : Finset α → Prop)
    [DecidablePred F] (k : ℕ) (e : α) (he : e ∈ S)
    (hh : ∀ X, X ⊆ S → F X → ∀ Y, Y ⊆ X → F Y)
    (hmax : ∀ X, X ⊆ S → F X → X.card ≤ k)
    (ha : ∀ X Y, X ⊆ S → Y ⊆ S → F X → F Y → Y.card < X.card →
      ∃ e ∈ X, e ∉ Y ∧ F (insert e Y))
    (hb : ∃ X, X ⊆ S ∧ F X ∧ X.card = k)
    (hdel : ¬ ∃ X, X ⊆ S.erase e ∧ F X ∧ X.card = k) :
    alternating S F k = 0 := by
  classical
  unfold alternating
  rw [sum_split S e he, ← sum_add_distrib]
  apply sum_eq_zero
  intro I hI
  have hIT : I ⊆ S.erase e := mem_powerset.mp hI
  have hIS : I ⊆ S := hIT.trans (erase_subset e S)
  have heI : e ∉ I := fun h => (by simp : e ∉ S.erase e) (hIT h)
  have hiff : F (insert e I) ↔ F I := by
    constructor
    · intro hF
      exact hh (insert e I) (insert_subset he hIS) hF I (subset_insert e I)
    · intro hF
      obtain ⟨Y, hIY, hYS, hFY, hYk⟩ := extend_basis S F k hmax ha hb I hIS hF
      have heY : e ∈ Y := by
        by_contra hne
        apply hdel
        exact ⟨Y, fun x hx => mem_erase.mpr ⟨by rintro rfl; exact hne hx, hYS hx⟩,
          hFY, hYk⟩
      exact hh Y hYS hFY (insert e I) (insert_subset heY hIY)
  by_cases hF : F I
  · have hcard : I.card < k := by
      have hle := hmax I hIS hF
      have hne : I.card ≠ k := fun heq => hdel ⟨I, hIT, hF, heq⟩
      omega
    have hsub : k - I.card = (k - (I.card + 1)) + 1 := by omega
    simp only [ite_eq_left hF, ite_eq_left (hiff.mpr hF), card_insert_of_notMem heI]
    rw [hsub, pow_succ]
    ring
  · simp [hF, hiff]

private theorem gap_bounds (S : Finset α) (F : Finset α → Prop)
    [DecidablePred F] (k : ℕ) (he : F ∅)
    (hh : ∀ X, X ⊆ S → F X → ∀ Y, Y ⊆ X → F Y)
    (hmax : ∀ X, X ⊆ S → F X → X.card ≤ k)
    (ha : ∀ X Y, X ⊆ S → Y ⊆ S → F X → F Y → Y.card < X.card →
      ∃ e ∈ X, e ∉ Y ∧ F (insert e Y))
    (hb : ∃ X, X ⊆ S ∧ F X ∧ X.card = k) :
    0 ≤ gap S F k ∧ (0 < k → 0 < gap S F k) := by
  classical
  induction S using Finset.strongInductionOn generalizing F k with
  | _ S ih =>
    by_cases hk0 : k = 0
    · subst k
      rw [gap_zero_rank S F hmax]
      exact ⟨le_refl 0, by omega⟩
    have hk : 0 < k := by omega
    obtain ⟨B, hBS, hFB, hBk⟩ := hb
    obtain ⟨e, heB⟩ := card_pos.mp (by omega : 0 < B.card)
    have heS : e ∈ S := hBS heB
    have hb : ∃ X, X ⊆ S ∧ F X ∧ X.card = k := ⟨B, hBS, hFB, hBk⟩
    by_cases hdel : ∃ X, X ⊆ S.erase e ∧ F X ∧ X.card = k
    · have hdownD : ∀ X, X ⊆ S.erase e → F X → ∀ Y, Y ⊆ X → F Y := by
        intro X hX hFX Y hYX
        exact hh X (hX.trans (erase_subset e S)) hFX Y hYX
      have hmaxD : ∀ X, X ⊆ S.erase e → F X → X.card ≤ k := by
        intro X hX hFX
        exact hmax X (hX.trans (erase_subset e S)) hFX
      have haugD : ∀ X Y, X ⊆ S.erase e → Y ⊆ S.erase e → F X → F Y →
          Y.card < X.card → ∃ e ∈ X, e ∉ Y ∧ F (insert e Y) := by
        intro X Y hX hY hFX hFY hcard
        exact ha X Y (hX.trans (erase_subset e S)) (hY.trans (erase_subset e S))
          hFX hFY hcard
      have hD := ih (S.erase e) (erase_ssubset heS) F k he hdownD hmaxD haugD hdel
      let G : Finset α → Prop := fun I => F (insert e I)
      have hG0 : G ∅ := by
        exact hh B hBS hFB (insert e ∅) (by simpa using singleton_subset_iff.mpr heB)
      have hdownC : ∀ X, X ⊆ S.erase e → G X → ∀ Y, Y ⊆ X → G Y := by
        intro X hX hFX Y hYX
        exact hh (insert e X) (insert_subset heS (hX.trans (erase_subset e S)))
          hFX (insert e Y) (insert_subset_insert e hYX)
      have hmaxC : ∀ X, X ⊆ S.erase e → G X → X.card ≤ k - 1 := by
        intro X hX hFX
        have heX : e ∉ X := fun h => (by simp : e ∉ S.erase e) (hX h)
        have hbound := hmax (insert e X)
          (insert_subset heS (hX.trans (erase_subset e S))) hFX
        rw [card_insert_of_notMem heX] at hbound
        omega
      have haugC : ∀ X Y, X ⊆ S.erase e → Y ⊆ S.erase e → G X → G Y →
          Y.card < X.card → ∃ a ∈ X, a ∉ Y ∧ G (insert a Y) := by
        intro X Y hX hY hFX hFY hcard
        have heX : e ∉ X := fun h => (by simp : e ∉ S.erase e) (hX h)
        have heY : e ∉ Y := fun h => (by simp : e ∉ S.erase e) (hY h)
        obtain ⟨a, haX, haY, hFa⟩ := ha (insert e X) (insert e Y)
          (insert_subset heS (hX.trans (erase_subset e S)))
          (insert_subset heS (hY.trans (erase_subset e S))) hFX hFY
          (by simpa only [card_insert_of_notMem heX, card_insert_of_notMem heY,
            Nat.add_lt_add_iff_right] using hcard)
        have hae : a ≠ e := fun h => haY (by simp [h])
        refine ⟨a, (mem_insert.mp haX).resolve_left hae, ?_, ?_⟩
        · intro h
          exact haY (mem_insert_of_mem h)
        · simpa only [G, insert_comm] using hFa
      have hbC : ∃ X, X ⊆ S.erase e ∧ G X ∧ X.card = k - 1 := by
        refine ⟨B.erase e, erase_subset_erase e hBS, ?_, ?_⟩
        · simpa only [G, insert_erase heB] using hFB
        · simp only [card_erase_of_mem heB, hBk]
      have hC := ih (S.erase e) (erase_ssubset heS) G (k - 1) hG0 hdownC hmaxC haugC hbC
      have hsplit := gap_split S F k hk e heS
      have hpos : 0 < gap S F k := by
        rw [hsplit]
        exact add_pos_of_pos_of_nonneg (hD.2 hk) hC.1
      exact ⟨le_of_lt hpos, fun _ => hpos⟩
    · have halt := alternating_coloop S F k e heS hh hmax ha hb hdel
      have hpos : 0 < gap S F k := by
        unfold gap
        rw [halt, sub_zero]
        exact bases_pos S F k hb
      exact ⟨le_of_lt hpos, fun _ => hpos⟩

theorem basis_gap (S : Finset α) (F : Finset α → Prop) [DecidablePred F]
    (k : ℕ) (he : F ∅)
    (hh : ∀ X, X ⊆ S → F X → ∀ Y, Y ⊆ X → F Y)
    (hmax : ∀ X, X ⊆ S → F X → X.card ≤ k)
    (ha : ∀ X Y, X ⊆ S → Y ⊆ S → F X → F Y → Y.card < X.card →
      ∃ e ∈ X, e ∉ Y ∧ F (insert e Y))
    (hb : ∃ X, X ⊆ S ∧ F X ∧ X.card = k)
    (hk : 0 < k) :
    (∑ I ∈ S.powerset, if F I then (-1 : ℤ) ^ (k - I.card) else 0) <
      (∑ I ∈ S.powerset, if F I ∧ I.card = k then (1 : ℤ) else 0) := by
  have h := (gap_bounds S F k he hh hmax ha hb).2 hk
  exact sub_pos.mp h

#print axioms Knapp.basis_gap
end Knapp
