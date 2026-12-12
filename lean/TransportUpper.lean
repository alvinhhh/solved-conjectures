import TransportModel
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

noncomputable section
namespace Transport

variable {A B : Type} [Fintype A] [Fintype B]

private def delta [DecidableEq A] (a a' k : A) : ℝ :=
  (if k = a then 1 else 0) - (if k = a' then 1 else 0)

private lemma sum_delta [DecidableEq A] (a a' : A) :
    ∑ k, delta a a' k = 0 := by
  simp [delta, Finset.sum_sub_distrib]

private def swap [DecidableEq A] [DecidableEq B]
    (p : A → B → ℝ) (a a' : A) (b b' : B) (t : ℝ) (k : A) (l : B) : ℝ :=
  p k l + delta a a' k * delta b b' l * t

private lemma swap_margins [DecidableEq A] [DecidableEq B]
    {p : A → B → ℝ} (hp : Margins p)
    {a a' : A} {b b' : B} (ha : a ≠ a') (hb : b ≠ b')
    {e t : ℝ} (he₁ : e ≤ p a b) (he₂ : e ≤ p a' b')
    (he₃ : e ≤ p a b') (he₄ : e ≤ p a' b)
    (ht₁ : -e ≤ t) (ht₂ : t ≤ e) :
    Margins (swap p a a' b b' t) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro k l
    have hnonneg := hp.1 k l
    by_cases hk : k = a <;> by_cases hk' : k = a' <;>
      by_cases hl : l = b <;> by_cases hl' : l = b' <;>
      simp_all [swap, delta] <;> linarith
  · intro k
    calc
      (∑ l, swap p a a' b b' t k l) =
          (∑ l, p k l) + delta a a' k * (∑ l, delta b b' l) * t := by
            simp only [swap, Finset.sum_add_distrib, Finset.sum_mul,
              Finset.mul_sum]
      _ = (Fintype.card B : ℝ) / (Fintype.card A : ℝ) := by
        rw [sum_delta, mul_zero, zero_mul, add_zero, hp.2.1 k]
  · intro l
    calc
      (∑ k, swap p a a' b b' t k l) =
          (∑ k, p k l) + (∑ k, delta a a' k) * delta b b' l * t := by
            simp only [swap, Finset.sum_add_distrib, Finset.sum_mul]
      _ = 1 := by rw [sum_delta, zero_mul, zero_mul, add_zero, hp.2.2 l]

private lemma swap_value [DecidableEq A] [DecidableEq B]
    (c p : A → B → ℝ) (a a' : A) (b b' : B) (t : ℝ) :
    value c (swap p a a' b b' t) = value c p +
      t * (c a b + c a' b' - c a b' - c a' b) := by
  simp [value, swap, delta, mul_add, mul_sub, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_ite, ite_mul]
  ring

theorem optimal_free {c p : A → B → ℝ}
    (hr : Rectangles c) (ho : Optimal c p) : Free p := by
  classical
  intro a a' b b' ha hb hp₁ hp₂ hp₃ hp₄
  let e := min (min (p a b) (p a' b')) (min (p a b') (p a' b))
  have he : 0 < e := lt_min (lt_min hp₁ hp₂) (lt_min hp₃ hp₄)
  have he₁ : e ≤ p a b := (min_le_left _ _).trans (min_le_left _ _)
  have he₂ : e ≤ p a' b' := (min_le_left _ _).trans (min_le_right _ _)
  have he₃ : e ≤ p a b' := (min_le_right _ _).trans (min_le_left _ _)
  have he₄ : e ≤ p a' b := (min_le_right _ _).trans (min_le_right _ _)
  have hplus := ho.2 (swap p a a' b b' e)
    (swap_margins ho.1 ha hb he₁ he₂ he₃ he₄ (by linarith) le_rfl)
  have hminus := ho.2 (swap p a a' b b' (-e))
    (swap_margins ho.1 ha hb he₁ he₂ he₃ he₄ le_rfl (by linarith))
  rw [swap_value] at hplus hminus
  have hzero : c a b + c a' b' - c a b' - c a' b = 0 := by
    nlinarith
  exact hr a a' b b' ha hb (by linarith)

private lemma other_positive {p : A → B → ℝ} (hp : Margins p)
    (i : A) (j : B) (hne : p i j ≠ 1) :
    ∃ k, k ≠ i ∧ 0 < p k j := by
  classical
  by_contra h
  have hzero : ∀ k, k ≠ i → p k j = 0 := by
    intro k hki
    have hnot : ¬ 0 < p k j := fun hk => h ⟨k, hki, hk⟩
    exact le_antisymm (le_of_not_gt hnot) (hp.1 k j)
  have hsum : (∑ k, p k j) = p i j := by
    apply Finset.sum_eq_single i
    · intro k _ hki
      exact hzero k hki
    · simp
  exact hne (hsum.symm.trans (hp.2.2 j))

theorem degree_bound {p : A → B → ℝ}
    (hm : 2 ≤ Fintype.card A) (hmn : Fintype.card A ≤ Fintype.card B)
    (hp : Margins p) (hf : Free p) (i : A) :
    degree p i ≤ (Fintype.card B - 1) / Fintype.card A + Fintype.card A - 1 := by
  classical
  let P : Finset B := Finset.univ.filter (fun j => p i j = 1)
  let S : Finset B := Finset.univ.filter (fun j => 0 < p i j ∧ p i j ≠ 1)
  have hP (j : B) : j ∈ P ↔ p i j = 1 := by simp [P]
  have hS (j : B) : j ∈ S ↔ 0 < p i j ∧ p i j ≠ 1 := by simp [S]
  have hdisj : Disjoint P S := by
    apply Finset.disjoint_left.mpr
    intro j hjP hjS
    exact ((hS j).mp hjS).2 ((hP j).mp hjP)
  have hdegree : degree p i = P.card + S.card := by
    have hset : Finset.univ.filter (fun j => 0 < p i j) = P ∪ S := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rw [hP, hS]
      constructor
      · intro hj
        by_cases heq : p i j = 1
        · exact Or.inl heq
        · exact Or.inr ⟨hj, heq⟩
      · rintro (hj | hj)
        · rw [hj]; norm_num
        · exact hj.1
    unfold degree
    rw [hset, Finset.card_union_of_disjoint hdisj]
  have hshared : S.card ≤ Fintype.card A - 1 := by
    have hw (j : ↥S) : ∃ k, k ≠ i ∧ 0 < p k j :=
      other_positive hp i j ((hS j).mp j.property).2
    choose f hfi hfp using hw
    let g : ↥S → ↥(Finset.univ.erase i) :=
      fun j => ⟨f j, by simp [hfi j]⟩
    have hg : Function.Injective g := by
      intro x y hxy
      apply Subtype.ext
      by_contra hne
      have heq : f x = f y := congrArg Subtype.val hxy
      exact hf i (f x) x y (Ne.symm (hfi x)) hne
        ((hS x).mp x.property).1
        (by simpa only [heq] using hfp y)
        ((hS y).mp y.property).1 (hfp x)
    calc
      S.card = Fintype.card ↥S := (Fintype.card_coe S).symm
      _ ≤ Fintype.card ↥(Finset.univ.erase i) := Fintype.card_le_of_injective g hg
      _ = Fintype.card A - 1 := by simp
  have hsumP : (∑ j ∈ P, p i j) = (P.card : ℝ) := by
    calc
      (∑ j ∈ P, p i j) = ∑ _j ∈ P, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact (hP j).mp hj
      _ = (P.card : ℝ) := by simp
  have hmass : (P.card : ℝ) ≤ (Fintype.card B : ℝ) / (Fintype.card A : ℝ) := by
    calc
      (P.card : ℝ) = ∑ j ∈ P, p i j := hsumP.symm
      _ ≤ ∑ j, p i j := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ P) (fun j _ _ => hp.1 i j)
      _ = _ := hp.2.1 i
  have hmpos : 0 < Fintype.card A := by omega
  have hmreal : (0 : ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast hmpos
  by_cases hSne : S.Nonempty
  · obtain ⟨j, hj⟩ := hSne
    have hjpos := ((hS j).mp hj).1
    have hjnot : j ∉ P := fun hjP => ((hS j).mp hj).2 ((hP j).mp hjP)
    have hmass' : (P.card : ℝ) <
        (Fintype.card B : ℝ) / (Fintype.card A : ℝ) := by
      have hle : (P.card : ℝ) + p i j ≤ (Fintype.card B : ℝ) /
          (Fintype.card A : ℝ) := by
        calc
          (P.card : ℝ) + p i j = ∑ k ∈ insert j P, p i k := by
            rw [Finset.sum_insert hjnot, hsumP]
            ring
          _ ≤ ∑ k, p i k := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) (fun k _ _ => hp.1 i k)
          _ = _ := hp.2.1 i
      linarith
    have hprod : P.card * Fintype.card A < Fintype.card B := by
      exact_mod_cast (lt_div_iff₀ hmreal).mp hmass'
    have hprivate : P.card ≤ (Fintype.card B - 1) / Fintype.card A := by
      apply (Nat.le_div_iff_mul_le hmpos).2
      apply Nat.le_of_lt_succ
      change P.card * Fintype.card A < (Fintype.card B - 1) + 1
      rw [Nat.sub_add_cancel (le_trans (by omega : 1 ≤ Fintype.card A) hmn)]
      exact hprod
    omega
  · have hScard : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hSne)
    have hprod : P.card * Fintype.card A ≤ Fintype.card B := by
      exact_mod_cast (le_div_iff₀ hmreal).mp hmass
    by_cases hPzero : P.card = 0
    · omega
    · have hlt : (P.card - 1) * Fintype.card A < P.card * Fintype.card A :=
        Nat.mul_lt_mul_of_pos_right (by omega) hmpos
      have hprivate : P.card - 1 ≤ (Fintype.card B - 1) / Fintype.card A := by
        apply (Nat.le_div_iff_mul_le hmpos).2
        omega
      omega

end Transport

#print axioms Transport.optimal_free
#print axioms Transport.degree_bound
