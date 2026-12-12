import TransportModel
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
open scoped BigOperators
namespace Transport

/-- The same slots, grouped into target blocks rather than source blocks. -/
def targetSlots (L R : ℕ) : Fin R × Fin L ≃ Fin (L * R) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm R L))

def slotLeaf {L R : ℕ} (s : Fin (L * R)) : Fin L :=
  (finProdFinEquiv.symm s).1

def slotTarget {L R : ℕ} (s : Fin (L * R)) : Fin R :=
  ((targetSlots L R).symm s).1

lemma slotLeaf_val {L R : ℕ} (s : Fin (L * R)) :
    (slotLeaf s).val = s.val / R := rfl

lemma slotTarget_val {L R : ℕ} (s : Fin (L * R)) :
    (slotTarget s).val = s.val / L := rfl

/-- Each integer slot contributes mass `1/L`. -/
def leafMass {L R : ℕ} (i : Fin L) (j : Fin R) : ℝ :=
  ∑ s : Fin (L * R), if slotLeaf s = i ∧ slotTarget s = j then 1 / (L : ℝ) else 0

lemma leafMass_nonneg {L R : ℕ} (i : Fin L) (j : Fin R) :
    0 ≤ leafMass i j := by
  unfold leafMass
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma leafMass_row {L R : ℕ} (i : Fin L) :
    ∑ j : Fin R, leafMass i j = (R : ℝ) / L := by
  classical
  unfold leafMass
  rw [Finset.sum_comm]
  have h (s : Fin (L * R)) :
      (∑ j : Fin R, if slotLeaf s = i ∧ slotTarget s = j then 1 / (L : ℝ) else 0) =
        if slotLeaf s = i then 1 / (L : ℝ) else 0 := by
    by_cases hs : slotLeaf s = i <;> simp [hs]
  simp_rw [h]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Fintype.sum_prod_type, slotLeaf, Equiv.symm_apply_apply]
  rw [Finset.sum_comm]
  simp [div_eq_mul_inv]

lemma leafMass_col {L R : ℕ} (hL : 0 < L) (j : Fin R) :
    ∑ i : Fin L, leafMass i j = 1 := by
  classical
  unfold leafMass
  rw [Finset.sum_comm]
  have h (s : Fin (L * R)) :
      (∑ i : Fin L, if slotLeaf s = i ∧ slotTarget s = j then 1 / (L : ℝ) else 0) =
        if slotTarget s = j then 1 / (L : ℝ) else 0 := by
    by_cases hs : slotTarget s = j <;> simp [hs]
  simp_rw [h]
  rw [← (targetSlots L R).sum_comp]
  simp only [Fintype.sum_prod_type, slotTarget, Equiv.symm_apply_apply]
  rw [Finset.sum_comm]
  simp [ne_of_gt hL]

lemma leafMass_support {L R : ℕ} {i : Fin L} {j : Fin R}
    (h : 0 < leafMass i j) :
    ∃ s : Fin (L * R), slotLeaf s = i ∧ slotTarget s = j := by
  classical
  by_contra hn
  push Not at hn
  have hz : leafMass i j = 0 := by
    unfold leafMass
    apply Finset.sum_eq_zero
    intro s _
    simp only [ite_eq_right_iff]
    intro hs
    exact (hn s hs.1 hs.2).elim
  linarith

lemma leafMass_order {L R : ℕ} {i i' : Fin L} {j j' : Fin R}
    (hi : i < i') (h : 0 < leafMass i j) (h' : 0 < leafMass i' j') : j ≤ j' := by
  obtain ⟨s, hs, hsj⟩ := leafMass_support h
  obtain ⟨t, ht, htj⟩ := leafMass_support h'
  have his : s.val / R < t.val / R := by
    simpa [← slotLeaf_val, hs, ht] using hi
  have hst : s.val ≤ t.val := by
    by_contra hn
    have hd : t.val / R ≤ s.val / R :=
      Nat.div_le_div_right (Nat.le_of_lt (Nat.lt_of_not_ge hn))
    omega
  have hd : s.val / L ≤ t.val / L := Nat.div_le_div_right hst
  change j.val ≤ j'.val
  simpa [← slotTarget_val, hsj, htj] using hd

lemma leafMass_free {L R : ℕ} : Free (@leafMass L R) := by
  intro i i' j j' hi hj h h' hcross hcross'
  rcases lt_or_gt_of_ne hi with hi | hi
  · exact hj (le_antisymm (leafMass_order hi h h') (leafMass_order hi hcross hcross'))
  · exact hj (le_antisymm (leafMass_order hi hcross' hcross) (leafMass_order hi h' h))

abbrev StarRow (L : ℕ) := Option (Fin L)
abbrev StarCol (k L R : ℕ) := Fin k ⊕ (Fin L ⊕ Fin R)

def starMass {k L R : ℕ} (a : ℝ) : StarRow L → StarCol k L R → ℝ
  | none, .inl _ => 1
  | none, .inr (.inl _) => a
  | none, .inr (.inr _) => 0
  | some _, .inl _ => 0
  | some i, .inr (.inl j) => if i = j then 1 - a else 0
  | some i, .inr (.inr j) => leafMass i j

lemma starMass_nonneg {k L R : ℕ} {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (i : StarRow L) (j : StarCol k L R) : 0 ≤ starMass a i j := by
  cases i with
  | none =>
    cases j with
    | inl j => simp [starMass]
    | inr j => cases j <;> simp [starMass, ha]
  | some i =>
    cases j with
    | inl j => simp [starMass]
    | inr j =>
      cases j with
      | inl j => simp only [starMass]; split_ifs <;> linarith
      | inr j => exact leafMass_nonneg i j

lemma starMass_center {k L R : ℕ} (a : ℝ) :
    (∑ j : StarCol k L R, starMass a none j) = (k : ℝ) + L * a := by
  simp [Fintype.sum_sum_type, starMass]

lemma starMass_leaf {k L R : ℕ} (a : ℝ) (i : Fin L) :
    (∑ j : StarCol k L R, starMass a (some i) j) = 1 - a + (R : ℝ) / L := by
  simp [Fintype.sum_sum_type, starMass, leafMass_row]

lemma starMass_column {k L R : ℕ} (hL : 0 < L) (a : ℝ) (j : StarCol k L R) :
    ∑ i : StarRow L, starMass a i j = 1 := by
  cases j with
  | inl j => simp [Fintype.sum_option, starMass]
  | inr j =>
    cases j with
    | inl j => simp [Fintype.sum_option, starMass]
    | inr j => simp [Fintype.sum_option, starMass, leafMass_col hL]

lemma starMass_center_shared {k L R : ℕ} {a : ℝ} (i : Fin L)
    (j : StarCol k L R) (h : 0 < starMass a none j)
    (h' : 0 < starMass a (some i) j) : j = .inr (.inl i) := by
  cases j with
  | inl j => simp [starMass] at h'
  | inr j =>
    cases j with
    | inl j =>
      by_cases hij : i = j
      · subst j; rfl
      · simp [starMass, hij] at h'
    | inr j => simp [starMass] at h

lemma starMass_leaves_shared {k L R : ℕ} {a : ℝ} {i i' : Fin L}
    (hi : i ≠ i') (j : StarCol k L R) (h : 0 < starMass a (some i) j)
    (h' : 0 < starMass a (some i') j) : ∃ r : Fin R, j = .inr (.inr r) := by
  cases j with
  | inl j => simp [starMass] at h
  | inr j =>
    cases j with
    | inl j =>
      have hij : i = j := by by_contra hn; simp [starMass, hn] at h
      have hij' : i' = j := by by_contra hn; simp [starMass, hn] at h'
      exact (hi (hij.trans hij'.symm)).elim
    | inr j => exact ⟨j, rfl⟩

lemma starMass_free {k L R : ℕ} (a : ℝ) : Free (@starMass k L R a) := by
  intro i i' j j' hi hj h h' hc hc'
  cases i with
  | none =>
    cases i' with
    | none => exact hi rfl
    | some i' =>
      exact hj ((starMass_center_shared i' j h hc').trans
        (starMass_center_shared i' j' hc h').symm)
  | some i =>
    cases i' with
    | none =>
      exact hj ((starMass_center_shared i j hc' h).trans
        (starMass_center_shared i j' h' hc).symm)
    | some i' =>
      have hii : i ≠ i' := fun he => hi (congrArg some he)
      obtain ⟨r, rfl⟩ := starMass_leaves_shared hii j h hc'
      obtain ⟨r', rfl⟩ := starMass_leaves_shared hii j' hc h'
      exact leafMass_free i i' r r' hii (fun he => hj (congrArg (Sum.inr ∘ Sum.inr) he))
        h h' hc hc'

lemma starMass_degree {k L R : ℕ} {a : ℝ} (ha : 0 < a) :
    degree (@starMass k L R a) none = k + L := by
  classical
  unfold degree
  rw [Finset.card_eq_sum_ones]
  simp only [Finset.sum_filter, Fintype.sum_sum_type]
  simp [starMass, ha]

/-- A rectangle-free uniform coupling attaining the prescribed center degree. -/
theorem coupling (m n : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (p : A → B → ℝ) (i : A),
      Fintype.card A = m ∧ Fintype.card B = n ∧ Margins p ∧ Free p ∧
        degree p i = (n - 1) / m + m - 1 := by
  let k := (n - 1) / m
  let L := m - 1
  let R := n - k - L
  have hmpos : 0 < m := by omega
  have hL : 0 < L := by dsimp [L]; omega
  have hLm : L + 1 = m := by dsimp [L]; omega
  have hkm : k * m < n := by
    have hd := Nat.div_mul_le_self (n - 1) m
    change k * m ≤ n - 1 at hd
    omega
  have hupper : n ≤ (k + 1) * m := by
    have hd : n - 1 < (k + 1) * m :=
      (Nat.div_lt_iff_lt_mul hmpos).mp (Nat.lt_succ_self k)
    omega
  have hkL : k + L ≤ n := by
    by_cases hk0 : k = 0
    · omega
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hprod : L ≤ k * L := by simpa using Nat.mul_le_mul_right L hk1
      have he : k * m = k + k * L := by rw [← hLm]; ring
      omega
  have hsum : k + (L + R) = n := by dsimp [R]; omega
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hLreal : (0 : ℝ) < L := by exact_mod_cast hL
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmreal
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLreal
  let a : ℝ := ((n : ℝ) / m - k) / L
  have hq : (k : ℝ) < (n : ℝ) / m := by
    apply (lt_div_iff₀ hmreal).mpr
    exact_mod_cast hkm
  have ha : 0 < a := div_pos (sub_pos.mpr hq) hLreal
  have hq' : (n : ℝ) / m ≤ k + 1 := by
    apply (div_le_iff₀ hmreal).mpr
    exact_mod_cast hupper
  have ha' : a ≤ 1 := by
    apply (div_le_iff₀ hLreal).mpr
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hcenter : (k : ℝ) + L * a = (n : ℝ) / m := by
    dsimp [a]
    field_simp
    ring
  have hleaf : 1 - a + (R : ℝ) / L = (n : ℝ) / m := by
    have hsumreal : (k : ℝ) + (L + R) = n := by exact_mod_cast hsum
    have hden : (m : ℝ) = L + 1 := by exact_mod_cast hLm.symm
    have hmul : (n : ℝ) / m * (L + 1) = n := by
      rw [← hden]
      exact div_mul_cancel₀ _ hmne
    have hmulR : (R : ℝ) / L * L = R := div_mul_cancel₀ _ hLne
    apply mul_left_cancel₀ hLne
    nlinarith
  have hA : Fintype.card (StarRow L) = m := by simpa [StarRow] using hLm
  have hB : Fintype.card (StarCol k L R) = n := by simpa [StarCol] using hsum
  refine ⟨StarRow L, StarCol k L R, inferInstance, inferInstance,
    @starMass k L R a, none, hA, hB, ?_, starMass_free a, ?_⟩
  · refine ⟨starMass_nonneg ha.le ha', ?_, starMass_column hL a⟩
    intro i
    rw [hB, hA]
    cases i with
    | none => exact (starMass_center a).trans hcenter
    | some i => exact (starMass_leaf a i).trans hleaf
  · rw [starMass_degree ha]
    change k + (m - 1) = k + m - 1
    exact (Nat.add_sub_assoc (le_trans (by norm_num : 1 ≤ 2) hm) k).symm

end Transport

#print axioms Transport.coupling
