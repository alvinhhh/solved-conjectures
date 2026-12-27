import FashionMove

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section
namespace FashionThree
open scoped Classical

variable {I A : Type} [Fintype I]

omit [Fintype I]

/-- Every integer between the sums of the endpoints is attainable. -/
theorem bias_fill (s : Finset I) (l u : I → ℤ) (t : ℤ)
    (hlu : ∀ i ∈ s, l i ≤ u i)
    (hl : (∑ i ∈ s, l i) ≤ t) (hu : t ≤ ∑ i ∈ s, u i) :
    ∃ v : I → ℤ, (∀ i ∈ s, l i ≤ v i ∧ v i ≤ u i) ∧ (∑ i ∈ s, v i) = t := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    simp only [Finset.sum_empty] at hl hu
    refine ⟨l, ?_, ?_⟩
    · simp
    · rw [Finset.sum_empty]
      omega
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hl hu
    have ha' := hlu a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, l i ≤ u i :=
      fun i hi => hlu i (Finset.mem_insert.mpr (.inr hi))
    have hsu := Finset.sum_le_sum hs
    let b := min (u a) (t - ∑ i ∈ s, l i)
    have hlb : l a ≤ b := le_min ha' (by omega)
    have hbu : b ≤ u a := min_le_left _ _
    have hbl : b ≤ t - ∑ i ∈ s, l i := min_le_right _ _
    have hub : t - (∑ i ∈ s, u i) ≤ b := le_min (by omega) (by omega)
    obtain ⟨v, hv, hsum⟩ := ih (t := t - b) hs (by omega) (by omega)
    let v' : I → ℤ := fun i => if i = a then b else v i
    have he : ∀ i ∈ s, v' i = v i :=
      fun i hi => ite_eq_right (fun h : i = a => ha (h ▸ hi))
    have hea : v' a = b := ite_eq_left rfl
    refine ⟨v', ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with h | h
      · subst i
        rw [hea]
        exact ⟨hlb, hbu⟩
      · rw [he i h]
        exact hv i h
    · rw [Finset.sum_insert ha, hea, Finset.sum_congr rfl he, hsum]
      omega

/-- Capping each nonnegative summand at the target preserves the lower bound. -/
theorem bias_cap (s : Finset I) (y : I → ℤ) {w : ℤ}
    (hn : ∀ i ∈ s, 0 ≤ y i) (hw : 1 ≤ w) (hm : w ≤ ∑ i ∈ s, y i) :
    w ≤ ∑ i ∈ s, min (y i) w := by
  by_cases h : ∃ i ∈ s, w ≤ y i
  · obtain ⟨i, hi, hy⟩ := h
    have hle := Finset.single_le_sum (f := fun j => min (y j) w)
      (fun j hj => le_min (hn j hj) (by omega)) hi
    rw [min_eq_right hy] at hle
    exact hle
  · refine hm.trans (Finset.sum_le_sum ?_)
    intro i hi
    have hy : ¬ w ≤ y i := fun hwi => h ⟨i, hi, hwi⟩
    exact le_min le_rfl (by omega)

theorem bias_sum (s : Finset I) (v y : I → ℤ) :
    (∑ i ∈ s, (2 * v i - y i)) = 2 * (∑ i ∈ s, v i) - ∑ i ∈ s, y i := by
  simp only [two_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Split the counts with total excess either `w` or `w + 1`. -/
theorem biased (s : Finset I) (y : I → ℤ) {w : ℤ}
    (hn : ∀ i ∈ s, 0 ≤ y i) (hw : 1 ≤ w) (hm : w ≤ ∑ i ∈ s, y i) :
    ∃ v : I → ℤ, (∀ i ∈ s, 0 ≤ v i ∧ v i ≤ y i ∧
      -1 ≤ 2 * v i - y i ∧ 2 * v i - y i ≤ w + 1) ∧
      w ≤ (∑ i ∈ s, (2 * v i - y i)) ∧ (∑ i ∈ s, (2 * v i - y i)) ≤ w + 1 := by
  let l : I → ℤ := fun i => y i / 2
  let u : I → ℤ := fun i => min (y i) ((y i + w + 1) / 2)
  have hlu : ∀ i ∈ s, l i ≤ u i := by
    intro i hi
    have hy := hn i hi
    dsimp [l, u]
    exact le_min (by omega) (by omega)
  have hl : (∑ i ∈ s, (2 * l i - y i)) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => ?_
    dsimp [l]
    omega
  have hu : w ≤ ∑ i ∈ s, (2 * u i - y i) := by
    refine (bias_cap s y hn hw hm).trans (Finset.sum_le_sum ?_)
    intro i _
    have h₁ : min (y i) w ≤ y i := min_le_left _ _
    have h₂ : min (y i) w ≤ w := min_le_right _ _
    have h₃ : (y i + min (y i) w + 1) / 2 ≤ u i := le_min (by omega) (by omega)
    omega
  rw [bias_sum] at hl hu
  let t := ((∑ i ∈ s, y i) + w + 1) / 2
  obtain ⟨v, hv, hsum⟩ := bias_fill s l u t hlu (by dsimp [t]; omega) (by dsimp [t]; omega)
  refine ⟨v, ?_, ?_⟩
  · intro i hi
    have hy := hn i hi
    obtain ⟨hlv, hvu⟩ := hv i hi
    have hvy : v i ≤ y i := hvu.trans (min_le_left _ _)
    have hvt : v i ≤ (y i + w + 1) / 2 := hvu.trans (min_le_right _ _)
    dsimp [l] at hlv
    exact ⟨by omega, hvy, by omega, by omega⟩
  · rw [bias_sum, hsum]
    dsimp [t]
    constructor <;> omega

end FashionThree
end

noncomputable section
namespace FashionThree
open scoped Classical

variable {I A : Type} [Fintype I]

theorem repair_outside (x : Col I) (b : I) :
    (∑ i ∈ Finset.univ.erase b, (x i).qty) = ext x b := by
  unfold ext size
  rw [← Finset.add_sum_erase Finset.univ (fun i => (x i).qty) (Finset.mem_univ b)]
  omega

/-- Bias the split outside part `b`, then put its remaining rebels on the smaller side. -/
theorem repair_bias {g : Game I} {x : Col I} {t : ℤ} {b : I}
    (hx : Good g t x) (hfan : ∀ i, (x i).fan = (g i).fan)
    (hqty : ∀ i, (x i).qty ≤ (g i).qty) (hd : t ≤ deg g b) (hw : ext x b < t)
    (hs : t + (t - ext x b) + 2 + ((g b).qty - (x b).qty) ≤ (x b).qty) :
    Fits g t := by
  let s := Finset.univ.erase b
  let y : I → ℤ := fun i => (g i).qty - (x i).qty
  let w := t - ext x b
  have hy : ∀ i, 0 ≤ y i := fun i => sub_nonneg.mpr (hqty i)
  have hw' : 1 ≤ w := by unfold w; omega
  have hm : (∑ i ∈ s, y i) = deg g b - ext x b := by
    change (∑ i ∈ Finset.univ.erase b, ((g i).qty - (x i).qty)) = ext g b - ext x b
    rw [Finset.sum_sub_distrib, repair_outside g b, repair_outside x b]
  obtain ⟨v, hv, hlo, hhi⟩ := biased s y (fun i _ => hy i) hw' (by unfold w; omega)
  let r : I → ℤ := fun i => if i = b then 0 else v i
  let p : Col I := fun i => ⟨r i, 0⟩
  let q : Col I := fun i => ⟨y i - r i, 0⟩
  have hrb : r b = 0 := ite_eq_left rfl
  have hr (i : I) (hi : i ∈ s) : r i = v i := ite_eq_right (Finset.mem_erase.mp hi).1
  have hsum (i : I) : ext p i + ext q i = deg g i - ext x i := by
    change ext p i + ext q i = ext g i - ext x i
    rw [← repair_outside p i, ← repair_outside q i, ← repair_outside g i,
      ← repair_outside x i, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    change r j + (y j - r j) = y j
    omega
  have hex : (∑ i ∈ s, (2 * v i - y i)) = ext p b - ext q b := by
    rw [← repair_outside p b, ← repair_outside q b, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    change 2 * v i - y i = r i - (y i - r i)
    rw [hr i hi]
    omega
  rw [hex] at hlo hhi
  have hbound (i : I) : 0 ≤ r i ∧ r i ≤ y i ∧
      (0 < r i → 2 * ext p i ≤ deg g i - t) ∧ 2 * ext q i ≤ deg g i - t := by
    have htot := hsum i
    have hb := hy b
    by_cases hi : i = b
    · subst i
      rw [hrb]
      unfold w at hlo
      exact ⟨le_rfl, hb, fun h => (lt_irrefl (0 : ℤ) h).elim, by omega⟩
    · have him : i ∈ s := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      obtain ⟨hl, hu, hmin, hmax⟩ := hv i him
      have hlarge : (x b).qty ≤ ext x i := by
        have h := two_le (q := fun j => (x j).qty) (fun j => (hx j).nonneg) hi
        unfold ext size
        omega
      have hdiff : ext p i - ext q i =
          ext p b - ext q b - y b - (2 * r i - y i) := by
        change (size p - r i) - (size q - (y i - r i)) =
          (size p - r b) - (size q - (y b - r b)) - y b - (2 * r i - y i)
        rw [hrb]
        omega
      change t + w + 2 + y b ≤ (x b).qty at hs
      rw [hr i him] at hdiff ⊢
      exact ⟨hl, hu, fun _ => by omega, by omega⟩
  refine ⟨x, p, q, hx, ?_, ?_, ?_⟩
  · intro i
    exact ⟨le_rfl, (hbound i).1, fun h => (lt_irrefl (0 : ℤ) h).elim, (hbound i).2.2.1⟩
  · intro i
    exact ⟨le_rfl, sub_nonneg.mpr (hbound i).2.1, fun h => (lt_irrefl (0 : ℤ) h).elim,
      fun _ => (hbound i).2.2.2⟩
  · intro i
    change (x i).qty + r i + (((g i).qty - (x i).qty) - r i) = (g i).qty ∧
      (x i).fan + 0 + 0 = (g i).fan
    rw [add_zero, add_zero, hfan i]
    exact ⟨by omega, rfl⟩

end FashionThree
end

noncomputable section
namespace FashionThree
open scoped Classical

variable {I A : Type} [Fintype I]

theorem pos_outside {g : Game I} {x : Col I} {t : ℤ} {i j : I}
    (hx : Good g t x) (hij : i ≠ j) : (x j).qty ≤ ext x i := by
  have hs : (x i).qty + (x j).qty ≤ size x :=
    two_le (q := fun k => (x k).qty) (fun k => (hx k).nonneg) hij
  unfold ext
  omega

/-- Separate the remaining rebels in part a from all the others. -/
theorem pos_cut {g : Game I} {x : Col I} {t : ℤ} {a : I}
    (hx : Good g t x) (hfan : ∀ i, (x i).fan = (g i).fan)
    (hqty : ∀ i, (x i).qty ≤ (g i).qty) (hd : t ≤ deg g a)
    (hcut : ∀ i, i ≠ a → (x i).qty < (g i).qty →
      2 * (deg g a - ext x a - ((g i).qty - (x i).qty)) ≤ deg g i - t) : Fits g t := by
  let y : Col I := fun i => ⟨if i = a then (g i).qty - (x i).qty else 0, 0⟩
  let z : Col I := fun i => ⟨if i = a then 0 else (g i).qty - (x i).qty, 0⟩
  have hrow (i : I) : (y i).qty + (z i).qty = (g i).qty - (x i).qty := by
    by_cases hi : i = a <;> simp [y, z, hi]
  have hy : size y = (g a).qty - (x a).qty := by simp [size, y]
  have hz : size z = deg g a - ext x a := by
    have hs : size y + size z = size g - size x := by
      unfold size
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => hrow i)
    unfold deg ext
    omega
  refine ⟨x, y, z, hx, ?_, ?_, ?_⟩
  · intro i
    refine ⟨le_rfl, ?_, ?_, ?_⟩
    · change 0 ≤ if i = a then (g i).qty - (x i).qty else 0
      split
      · exact sub_nonneg.mpr (hqty i)
      · exact le_rfl
    · intro h
      exact (lt_irrefl (0 : ℤ) h).elim
    · intro h
      by_cases hi : i = a
      · subst i
        have he : ext y a = 0 := by
          unfold ext
          rw [hy]
          simp [y]
        rw [he]
        omega
      · simp [y, hi] at h
  · intro i
    refine ⟨le_rfl, ?_, ?_, ?_⟩
    · change 0 ≤ if i = a then 0 else (g i).qty - (x i).qty
      split
      · exact le_rfl
      · exact sub_nonneg.mpr (hqty i)
    · intro h
      exact (lt_irrefl (0 : ℤ) h).elim
    · intro h
      have hi : i ≠ a := by
        intro he
        subst i
        simp [z] at h
      have hzi : (z i).qty = (g i).qty - (x i).qty := by simp [z, hi]
      change 0 < (z i).qty at h
      rw [hzi] at h
      unfold ext
      rw [hz, hzi]
      exact hcut i hi (sub_pos.mp h)
  · intro i
    constructor
    · have hs := hrow i
      omega
    · change (x i).fan + 0 + 0 = (g i).fan
      rw [add_zero, add_zero, hfan i]

/-- Filling part b keeps its outside count fixed and can only help fans elsewhere. -/
theorem pos_fill {g : Game I} {x : Col I} {t : ℤ} {b : I}
    (hx : Good g t x) (hfan : ∀ i, (x i).fan = (g i).fan)
    (hqty : ∀ i, (x i).qty ≤ (g i).qty) (hb : (x b).fan < (x b).qty)
    (hout : ∀ i, i ≠ b → t ≤ ext x i)
    (honly : ¬ ∃ i, i ≠ b ∧ (x i).fan < (x i).qty) : Fits g t := by
  let u : Col I := fun i => ⟨if i = b then (g i).qty else (x i).qty, (x i).fan⟩
  have hub : (u b).qty = (g b).qty := by simp [u]
  have huo (i : I) (hi : i ≠ b) : (u i).qty = (x i).qty := by simp [u, hi]
  have hxu (i : I) : (x i).qty ≤ (u i).qty := by
    change (x i).qty ≤ if i = b then (g i).qty else (x i).qty
    split
    · exact hqty i
    · exact le_rfl
  have huq (i : I) : (u i).qty ≤ (g i).qty := by
    change (if i = b then (g i).qty else (x i).qty) ≤ (g i).qty
    split
    · exact le_rfl
    · exact hqty i
  have he : ext u b = ext x b := by
    have hs : ∑ j ∈ Finset.univ.erase b, (u j).qty =
        ∑ j ∈ Finset.univ.erase b, (x j).qty := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      exact huo j (Finset.mem_erase.mp hj).1
    unfold ext size
    rw [← Finset.add_sum_erase Finset.univ (fun j => (u j).qty) (Finset.mem_univ b),
        ← Finset.add_sum_erase Finset.univ (fun j => (x j).qty) (Finset.mem_univ b), hs]
    omega
  have hle := ext_le (x := x) (y := u) hxu
  have hu : Good g t u := by
    intro i
    refine ⟨(hx i).lower, (hx i).upper.trans (hxu i), ?_, ?_⟩
    · intro h
      have hp := (hx i).pro h
      have hm := hle i
      omega
    · intro h
      by_cases hi : i = b
      · subst i
        rw [he]
        exact (hx b).con hb
      · rw [huo i hi] at h
        exact (honly ⟨i, hi, h⟩).elim
  refine split_rest_of hu hfan huq ?_
  intro i hi
  have hne : i ≠ b := by
    intro heq
    subst i
    rw [hub] at hi
    exact lt_irrefl _ hi
  exact (hout i hne).trans (hle i)

/-- One active color at a positive threshold. -/
theorem positive_one {g : Game I} {x : Col I} {t : ℤ}
    (hx : Good g t x) (hfan : ∀ i, (x i).fan = (g i).fan)
    (hqty : ∀ i, (x i).qty ≤ (g i).qty) (hd : ∀ i, t ≤ deg g i)
    (ht : 0 < t) (ha : Active x) : Fits g t := by
  obtain ⟨a, ha⟩ := ha
  by_cases hbad : ∃ b, b ≠ a ∧ (x b).qty < (g b).qty ∧
      deg g b - t < 2 * (deg g a - ext x a - ((g b).qty - (x b).qty))
  · obtain ⟨b, _, hyb, hfail⟩ := hbad
    have hap := (hx a).pro ha
    have hxa : (x a).fan = (x a).qty := by
      refine le_antisymm (hx a).upper (le_of_not_gt ?_)
      intro hr
      have har := (hx a).con hr
      omega
    rw [hxa] at ha
    have hqa := hqty a
    have hlarge : (g a).qty + ((g b).qty - (x b).qty) < (x b).qty := by
      unfold deg ext at hap hfail
      omega
    have hbf : (x b).fan = 0 := by
      have hlo := (hx b).lower
      by_contra hn
      have hbp := (hx b).pro (by omega)
      unfold deg ext at hbp hfail
      omega
    have hb : (x b).fan < (x b).qty := by omega
    have hbig : t < (x b).qty := by
      have hbc := (hx b).con hb
      unfold deg ext at hap hbc
      omega
    have hout (i : I) (hi : i ≠ b) : t ≤ ext x i :=
      hbig.le.trans (pos_outside hx hi)
    by_cases hw : ext x b < t
    · by_cases hc : ∃ c, c ≠ b ∧ (x c).fan < (x c).qty
      · obtain ⟨c, hcb, hc⟩ := hc
        have hrc := (hx c).con hc
        have hqc := hqty c
        have hsmall := pos_outside hx hcb.symm
        refine repair_bias hx hfan hqty (hd b) hw ?_
        unfold deg ext at hap hrc
        omega
      · exact pos_fill hx hfan hqty hb hout hc
    · refine split_rest_of hx hfan hqty ?_
      intro i _
      by_cases hi : i = b
      · subst i
        exact le_of_not_gt hw
      · exact hout i hi
  · refine pos_cut hx hfan hqty (hd a) ?_
    intro i hi hq
    exact le_of_not_gt (fun hf => hbad ⟨i, hi, hq, hf⟩)

end FashionThree
end

#print axioms FashionThree.bias_fill
#print axioms FashionThree.bias_cap
#print axioms FashionThree.bias_sum
#print axioms FashionThree.biased
#print axioms FashionThree.repair_outside
#print axioms FashionThree.repair_bias
#print axioms FashionThree.pos_outside
#print axioms FashionThree.pos_cut
#print axioms FashionThree.pos_fill
#print axioms FashionThree.positive_one
