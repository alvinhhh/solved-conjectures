import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.NumberField.DedekindZeta

/-!
# Two independent factors cannot fit into a linearly growing family

If the number of objects of size at most x is asymptotic to c x with
c positive, the sum of reciprocal sizes diverges. A size-preserving
injection of ordered pairs into a second such family would bound that
sum by the ratio of the two asymptotic constants.
-/

open Filter Finset
open scoped Topology

namespace RowTrade

variable {α β : Type*}

private theorem scale_limit {a : ℝ → ℝ} {c : ℝ}
    (h : Tendsto (fun x => a x / x) atTop (𝓝 c)) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun x => a (x / d) / x) atTop (𝓝 (c / d)) := by
  refine ((h.comp (tendsto_id.atTop_div_const hd)).div_const d).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change a (x / d) / (x / d) / d = _
  rw [div_div_eq_mul_div, div_right_comm, mul_div_cancel_right₀ _ hd.ne']

private theorem large_reciprocals (a : α → ℝ) (ha : ∀ i, 0 < a i)
    (A : ℝ → Finset α) (hA : ∀ x i, i ∈ A x ↔ a i ≤ x) {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun x => ((A x).card : ℝ) / x) atTop (𝓝 c)) :
    ¬ Summable (fun i => c / a i) := by
  classical
  intro hs
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp hs (c*c/2) (by positivity)
  have hl := (h.sub (tendsto_id.const_div_atTop (s.card : ℝ))).mul_const c
  rw [sub_zero] at hl
  obtain ⟨x,hx,hlarge⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hl.eventually (lt_mem_nhds (show c*c/2 < c*c from half_lt_self (by positivity))))).exists
  change c*c/2 < (((A x).card : ℝ) / x - (s.card : ℝ) / x) * c at hlarge
  have hcard : ((A x).card : ℝ) - s.card ≤ ((A x \ s).card : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (card_le_card_sdiff_add_card (s := A x) (t := s))
  apply (hs (A x \ s) sdiff_disjoint).not_ge
  refine hlarge.le.trans ?_
  calc
    _ = (((A x).card : ℝ) - s.card) * (c / x) := by rw [← sub_div, div_mul_eq_mul_div,
      mul_div_assoc]
    _ ≤ ((A x \ s).card : ℝ) * (c / x) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _ ∈ A x \ s, c / x := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ A x \ s, c / a i := sum_le_sum fun i hi =>
      div_le_div_of_nonneg_left hc.le (ha i) ((hA x i).mp (mem_sdiff.mp hi).1)
    _ ≤ _ := Real.le_norm_self _

theorem no_pair_embedding (a : α → ℝ) (b : β → ℝ) (ha : ∀ i, 0 < a i)
    (A : ℝ → Finset α) (B : ℝ → Finset β)
    (hA : ∀ x i, i ∈ A x ↔ a i ≤ x) (hB : ∀ x j, j ∈ B x ↔ b j ≤ x)
    {c d : ℝ} (hc : 0 < c)
    (h : Tendsto (fun x => ((A x).card : ℝ) / x) atTop (𝓝 c))
    (k : Tendsto (fun x => ((B x).card : ℝ) / x) atTop (𝓝 d))
    (F : α × α → β) (hinj : Function.Injective F)
    (hF : ∀ z, b (F z) = a z.1 * a z.2) : False := by
  classical
  refine large_reciprocals a ha A hA hc h <| summable_of_sum_le (c := d)
    (fun i => div_nonneg hc.le (ha i).le) ?_
  intro s
  refine le_of_tendsto_of_tendsto (tendsto_finsetSum s
    (fun i _ => scale_limit (a := fun x => (A x).card) h (ha i))) k ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hcard : (s.sigma (fun i => A (x / a i))).card ≤ (B x).card := by
    refine card_le_card_of_injOn (fun z => F (z.1,z.2)) ?_ ?_
    · intro z hz
      rw [Finset.mem_coe, hB, hF, mul_comm]
      exact (le_div_iff₀ (ha _)).mp ((hA _ _).mp (mem_sigma.mp hz).2)
    · rintro ⟨i,u⟩ _ ⟨j,v⟩ _ eq
      have he : (i,u) = (j,v) := hinj eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rfl
  rw [card_sigma] at hcard
  change (∑ i ∈ s, ((A (x / a i)).card : ℝ) / x) ≤ (B x).card / x
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hx.le

end RowTrade

#print axioms RowTrade.no_pair_embedding

/-!
# Excluding finitely many primes from ideal counts

A forbidden prime P multiplies the leading constant by 1 − 1/N(P).
Even after finitely many such exclusions, two independent copies
cannot embed norm-preservingly into the ideals of another number field.
-/

open Filter Finset NumberField Ideal
open scoped Topology nonZeroDivisors

noncomputable section

namespace RowTrade

variable {K : Type} [Field K] [NumberField K]

private def eligible (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Prop :=
  I ≠ 0 ∧ ∀ P ∈ S, ¬ P ∣ I

private def level (K : Type) [Field K] [NumberField K] (x : ℝ) : Finset (Ideal (𝓞 K)) := by
  classical
  exact (finite_setOfPred_absNorm_le (S := 𝓞 K) ⌊x⌋₊).toFinset.filter
    (fun I => (absNorm I : ℝ) ≤ x)

private theorem mem_level (x : ℝ) (I : Ideal (𝓞 K)) : I ∈ level K x ↔ (absNorm I : ℝ) ≤ x := by
  classical
  rw [level, mem_filter]
  refine and_iff_right_of_imp fun h => ?_
  rw [Set.Finite.mem_toFinset]
  exact Nat.le_floor h

private def sieved (S : Finset (Ideal (𝓞 K))) (x : ℝ) : Finset (Ideal (𝓞 K)) := by
  classical
  exact (level K x).filter (eligible S)

private theorem mem_sieved (S : Finset (Ideal (𝓞 K))) (x : ℝ) (I : Ideal (𝓞 K)) :
    I ∈ sieved S x ↔ (absNorm I : ℝ) ≤ x ∧ eligible S I := by
  classical
  rw [sieved, mem_filter, mem_level]

private theorem norm_positive {I : Ideal (𝓞 K)} (hi : I ≠ 0) : 0 < (absNorm I : ℝ) :=
  Nat.cast_pos.mpr (absNorm_pos_iff_mem_nonZeroDivisors.mpr
    (mem_nonZeroDivisors_iff_ne_zero.mpr hi))

private theorem count_empty (K : Type) [Field K] [NumberField K] (x : ℝ) :
    (sieved (∅ : Finset (Ideal (𝓞 K))) x).card =
      Nat.card {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} := by
  let e : ↥(sieved (∅ : Finset (Ideal (𝓞 K))) x) ≃
      {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} :=
    { toFun := fun I =>
        ⟨⟨I.val, mem_nonZeroDivisors_iff_ne_zero.mpr
          ((mem_sieved _ _ _).mp I.property).2.1⟩, ((mem_sieved _ _ _).mp I.property).1⟩
      invFun := fun I =>
        ⟨I.val.val, (mem_sieved _ _ _).mpr
          ⟨I.property, mem_nonZeroDivisors_iff_ne_zero.mp I.val.property, by simp⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

open Classical in
private theorem count_insert (S : Finset (Ideal (𝓞 K))) (hs : ∀ Q ∈ S, Prime Q)
    (P : Ideal (𝓞 K)) (hp : Prime P) (hn : P ∉ S) (x : ℝ) :
    (sieved S (x / absNorm P)).card + (sieved (insert P S) x).card =
      (sieved S x).card := by
  have hpos := norm_positive hp.ne_zero
  have hgood : sieved (insert P S) x = (sieved S x).filter (fun I => ¬ P ∣ I) := by
    ext I
    simp only [mem_sieved, eligible, mem_filter, forall_mem_insert]
    tauto
  have hbad : (sieved S x).filter (fun I => P ∣ I) =
      (sieved S (x / absNorm P)).image (P * ·) := by
    ext I
    rw [mem_filter, mem_sieved, mem_image]
    constructor
    · rintro ⟨⟨hx,hi,hg⟩, J, rfl⟩
      refine ⟨J,(mem_sieved _ _ _).mpr ⟨?_,?_,?_⟩,rfl⟩
      · rw [le_div_iff₀ hpos, mul_comm]
        rwa [map_mul, Nat.cast_mul] at hx
      · exact fun hj => hi (by rw [hj,mul_zero])
      · exact fun Q hQ h => hg Q hQ (dvd_mul_of_dvd_right h P)
    · rintro ⟨J,hj,rfl⟩
      obtain ⟨hx,hi,hg⟩ := (mem_sieved _ _ _).mp hj
      refine ⟨⟨?_,mul_ne_zero hp.ne_zero hi,?_⟩,dvd_mul_right _ _⟩
      · rw [map_mul,Nat.cast_mul,mul_comm]
        exact (le_div_iff₀ hpos).mp hx
      · intro Q hQ hd
        rcases (hs Q hQ).dvd_or_dvd hd with h | h
        · exact hn ((prime_dvd_prime_iff_eq (hs Q hQ) hp).mp h ▸ hQ)
        · exact hg Q hQ h
  have hinj : Function.Injective (fun I : Ideal (𝓞 K) => P * I) :=
    fun _ _ h => mul_left_cancel₀ hp.ne_zero h
  rw [hgood, ← card_image_of_injective _ hinj, ← hbad, card_filter_add_card_filter_not]

private theorem count_limit (S : Finset (Ideal (𝓞 K))) (hs : ∀ P ∈ S, Prime P) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun x : ℝ => ((sieved S x).card : ℝ) / x) atTop (𝓝 c) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨dedekindZeta_residue K, dedekindZeta_residue_pos K, ?_⟩
    simp only [count_empty]
    exact NumberField.Ideal.tendsto_norm_le_div_atTop₀ K
  | @insert P S hn ih =>
    rw [forall_mem_insert] at hs
    obtain ⟨c,hc,hlim⟩ := ih hs.2
    have hpos := norm_positive hs.1.ne_zero
    have hone : 1 < (absNorm P : ℝ) := by
      have hne : absNorm P ≠ 1 := fun h => hs.1.not_isUnit
        (Ideal.isUnit_iff.mpr (absNorm_eq_one_iff.mp h))
      have h : 0 < absNorm P := Nat.cast_pos.mp hpos
      exact_mod_cast (show 1 < absNorm P by omega)
    refine ⟨c - c / absNorm P, sub_pos.mpr (div_lt_self hc hone), ?_⟩
    have hscale := (hlim.comp (tendsto_id.atTop_div_const hpos)).div_const (absNorm P : ℝ)
    refine (hlim.sub hscale).congr' ?_
    filter_upwards with x
    change ((sieved S x).card : ℝ) / x -
      ((sieved S (x / absNorm P)).card : ℝ) / (x / absNorm P) / absNorm P = _
    rw [div_div_eq_mul_div, div_right_comm, mul_div_cancel_right₀ _ hpos.ne',
      ← sub_div, ← count_insert S hs.2 P hs.1 hn x, Nat.cast_add, add_sub_cancel_left]

theorem no_ideal_pair {L : Type} [Field L] [NumberField L]
    (S : Finset (Ideal (𝓞 K))) (hs : ∀ P ∈ S, Prime P)
    (F : {I : Ideal (𝓞 K) // I ≠ 0 ∧ ∀ P ∈ S, ¬ P ∣ I} ×
      {I : Ideal (𝓞 K) // I ≠ 0 ∧ ∀ P ∈ S, ¬ P ∣ I} → Ideal (𝓞 L))
    (hinj : Function.Injective F)
    (hF : ∀ z, absNorm (F z) = absNorm z.1.val * absNorm z.2.val) : False := by
  classical
  obtain ⟨c,hc,hlim⟩ := count_limit S hs
  let A := fun x => (sieved S x).subtype (eligible S)
  have hcard (x : ℝ) : (A x).card = (sieved S x).card := by
    unfold A
    rw [Finset.card_subtype, filter_true_of_mem]
    exact fun I h => ((mem_sieved _ _ _).mp h).2
  have hb (x : ℝ) : (level L x).card =
      Nat.card {I : Ideal (𝓞 L) // (absNorm I : ℝ) ≤ x} := by
    let e : ↥(level L x) ≃ {I : Ideal (𝓞 L) // (absNorm I : ℝ) ≤ x} :=
      Equiv.subtypeEquivRight fun I => mem_level x I
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  refine no_pair_embedding (fun I : {I : Ideal (𝓞 K) // eligible S I} => absNorm I.val)
    (fun I : Ideal (𝓞 L) => absNorm I) (fun I => norm_positive I.property.1)
    A (level L) ?_ mem_level hc ?_ (d := dedekindZeta_residue L) ?_ F hinj ?_
  · intro x I
    exact Finset.mem_subtype.trans ((mem_sieved _ _ _).trans (and_iff_left I.property))
  · simp only [hcard]
    exact hlim
  · simp only [hb]
    exact NumberField.Ideal.tendsto_norm_le_div_atTop L
  · intro z
    have heq := congrArg (fun n : ℕ => (n : ℝ)) (hF z)
    rw [Nat.cast_mul] at heq
    exact heq

end RowTrade

#print axioms RowTrade.no_ideal_pair
