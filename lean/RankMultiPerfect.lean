import RankMultiDefs
import Mathlib.Tactic.Abel

noncomputable section
open Classical

namespace RankKernel

variable {F I J K R : Type*} [Field F] [Fintype (I → F)] [Fintype K]

omit [Field F] in
private theorem near_eq_update {L : Type*} [DecidableEq L] (w c : L → F)
    (h : ∀ i j, w i ≠ c i → w j ≠ c j → i = j)
    (k : L) (hk : w k ≠ c k) : c = Function.update w k (c k) := by
  funext i
  by_cases hi : i = k
  · subst i
    simp
  · rw [Function.update_of_ne hi]
    by_contra hci
    exact hi (h i k (Ne.symm hci) hk)

omit [Field F] in
private theorem near_update {L : Type*} [DecidableEq L] (w : L → F) (k : L) (v : F) :
    ∀ i j, w i ≠ Function.update w k v i →
      w j ≠ Function.update w k v j → i = j := by
  intro i j hi hj
  have hik : i = k := by
    by_contra h
    exact hi (Function.update_of_ne h v w).symm
  have hjk : j = k := by
    by_contra h
    exact hj (Function.update_of_ne h v w).symm
  exact hik.trans hjk.symm

omit [Fintype K] in
private theorem sum_change (w c : ((K × (I → F)) ⊕ J) → F)
    (k : K) (h : multiSum w k ≠ multiSum c k) :
    ∃ z, w (.inl (k, z)) ≠ c (.inl (k, z)) := by
  by_contra hn
  apply h
  unfold multiSum
  apply Finset.sum_congr rfl
  intro z _
  have he : w (.inl (k, z)) = c (.inl (k, z)) := by
    by_contra hz
    exact hn ⟨z, hz⟩
  rw [he]

omit [Fintype K] in
private theorem sum_near (w c : ((K × (I → F)) ⊕ J) → F)
    (h : ∀ i j, w i ≠ c i → w j ≠ c j → i = j) :
    ∀ i j, multiSum w i ≠ multiSum c i → multiSum w j ≠ multiSum c j → i = j := by
  intro i j hi hj
  obtain ⟨z, hz⟩ := sum_change w c i hi
  obtain ⟨v, hv⟩ := sum_change w c j hj
  exact congrArg Prod.fst (Sum.inl.inj (h _ _ hz hv))

omit [Fintype K] in
private theorem sum_update (w : ((K × (I → F)) ⊕ J) → F)
    (k : K) (z : I → F) (v : F) (i : K) :
    multiSum (Function.update w (.inl (k, z)) v) i =
      multiSum w i + if i = k then v⁻¹ - (w (.inl (k, z)))⁻¹ else 0 := by
  unfold multiSum
  by_cases hi : i = k
  · subst i
    rw [ite_eq_left rfl]
    calc
      _ = ∑ s : I → F, ((w (.inl (k, s)))⁻¹ +
          if s = z then v⁻¹ - (w (.inl (k, z)))⁻¹ else 0) := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : s = z
        · subst s
          simp only [Function.update_self, ite_true]
          abel
        · simp [hs]
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  · simp [hi]

private theorem moment_update (w : ((K × (I → F)) ⊕ J) → F)
    (k : K) (z : I → F) (v : F) :
    multiMoment (Function.update w (.inl (k, z)) v) =
      multiMoment w + (v⁻¹ - (w (.inl (k, z)))⁻¹) • z := by
  unfold multiMoment
  calc
    _ = ∑ i : K, ∑ s : I → F, ((w (.inl (i, s)))⁻¹ • s +
        if i = k then (if s = z then (v⁻¹ - (w (.inl (k, z)))⁻¹) • z else 0)
        else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro s _
      by_cases hi : i = k
      · subst i
        by_cases hs : s = z
        · subst s
          simp only [Function.update_self, ite_true, sub_smul]
          abel
        · simp [hs]
      · simp [hi]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hi
        simp [hi]
      · simp

omit [Field F] [Fintype (I → F)] [Fintype K] in
private theorem tail_update (w : ((K × (I → F)) ⊕ J) → F) (k : K) (z : I → F) (v : F) :
    (fun j => Function.update w (.inl (k, z)) v (.inr j)) = fun j => w (.inr j) := by
  funext j
  simp

omit [Fintype K] in
private theorem left_eq_of_sum (w c : ((K × (I → F)) ⊕ J) → F)
    (he : multiSum c = multiSum w)
    (h : ∀ i j, w i ≠ c i → w j ≠ c j → i = j) :
    ∀ r, w (.inl r) = c (.inl r) := by
  rintro ⟨k, z⟩
  by_contra hr
  have heq := near_eq_update w c h (.inl (k, z)) hr
  have hs := sum_update w k z (c (.inl (k, z))) k
  rw [← heq, he, ite_eq_left rfl] at hs
  have hinv := sub_eq_zero.mp (add_left_cancel (hs.symm.trans (add_zero _).symm))
  exact hr (by simpa only [inv_inv] using congrArg (fun x : F => x⁻¹) hinv.symm)

/-- Correct the block sums first. A nonzero change fixes one block and
then the moment fixes one letter in it. Without a change, correct the tail. -/
theorem multi_perfect [Fintype (R → F)]
    (P : (J → F) →ₗ[F] (I → F)) (Q : (K → F) →ₗ[F] (R → F))
    (hp : Syndromes P) (hq : Syndromes Q) : Perfect (multiCode P Q) := by
  intro w
  obtain ⟨a, ha, hau⟩ := hq (multiSum w) 0
  have hfix : ∀ d ∈ multiCode P Q, (∀ i j, w i ≠ d i → w j ≠ d j → i = j) →
      multiSum d = a := by
    intro d hd h
    exact hau _ ⟨hd.1, sum_near w d h⟩
  by_cases he : a = multiSum w
  · obtain ⟨t, ht, htu⟩ := hp (fun j => w (.inr j))
      (fun i => (multiMoment w i)⁻¹)
    let c : ((K × (I → F)) ⊕ J) → F := Sum.elim (fun r => w (.inl r)) t
    have hw : Q (multiSum w) = 0 := he ▸ ha.1
    refine ⟨c, ⟨⟨hw, ht.1⟩, ?_⟩, ?_⟩
    · intro i j hi hj
      cases i with
      | inl r => exact (hi rfl).elim
      | inr k =>
        cases j with
        | inl r => exact (hj rfl).elim
        | inr l => exact congrArg Sum.inr (ht.2 k l hi hj)
    · intro d hd
      have hl := left_eq_of_sum w d ((hfix d hd.1 hd.2).trans he) hd.2
      have hm : multiMoment d = multiMoment w := by
        unfold multiMoment
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro z _
        rw [hl (k, z)]
      have hds : P (fun j => d (.inr j)) = fun i => (multiMoment w i)⁻¹ := by
        rw [← hm]
        exact hd.1.2
      have hdt : (fun j => d (.inr j)) = t := htu _ ⟨hds, by
        intro i j hi hj
        exact Sum.inr.inj (hd.2 (.inr i) (.inr j) hi hj)⟩
      funext i
      cases i with
      | inl r => exact (hl r).symm
      | inr j => exact congrFun hdt j
  · have hex : ∃ k, multiSum w k ≠ a k := by
      by_contra hn
      apply he
      funext k
      by_contra hk
      exact hn ⟨k, Ne.symm hk⟩
    obtain ⟨k, hk⟩ := hex
    let δ := a k - multiSum w k
    have hδ : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
    let u : I → F := fun i => (P (fun j => w (.inr j)) i)⁻¹
    let z := δ⁻¹ • (u - multiMoment w)
    let v := ((w (.inl (k, z)))⁻¹ + δ)⁻¹
    let c := Function.update w (.inl (k, z)) v
    have hv : v⁻¹ - (w (.inl (k, z)))⁻¹ = δ := by
      dsimp [v]
      rw [inv_inv, add_sub_cancel_left]
    have hsc : multiSum c = a := by
      funext i
      unfold c
      rw [sum_update]
      by_cases hi : i = k
      · subst i
        rw [ite_eq_left rfl, hv]
        unfold δ
        abel
      · rw [ite_eq_right hi, add_zero]
        by_contra h
        exact hi (ha.2 i k h hk)
    have hmc : multiMoment c = u := by
      unfold c
      rw [moment_update, hv]
      unfold z
      rw [smul_smul, mul_inv_cancel₀ hδ, one_smul]
      abel
    have hc : c ∈ multiCode P Q := by
      change Q (multiSum c) = 0 ∧
        P (fun j => c (.inr j)) = fun i => (multiMoment c i)⁻¹
      rw [hsc, hmc]
      refine ⟨ha.1, ?_⟩
      unfold c
      rw [tail_update]
      simp only [u, inv_inv]
    refine ⟨c, ⟨hc, near_update w (.inl (k, z)) v⟩, ?_⟩
    intro d hd
    have hsd := hfix d hd.1 hd.2
    obtain ⟨s, hs⟩ := sum_change w d k (by rw [hsd]; exact hk)
    have hdu := near_eq_update w d hd.2 (.inl (k, s)) hs
    have hdiff : (d (.inl (k, s)))⁻¹ - (w (.inl (k, s)))⁻¹ = δ := by
      have h := sum_update w k s (d (.inl (k, s))) k
      rw [← hdu, hsd, ite_eq_left rfl] at h
      unfold δ
      rw [h, add_sub_cancel_left]
    have hmd : multiMoment d = u := by
      have ht : (fun j => d (.inr j)) = fun j => w (.inr j) := by
        rw [hdu, tail_update]
      funext i
      have hm := congrFun hd.1.2 i
      rw [ht] at hm
      simpa only [inv_inv] using congrArg (fun x : F => x⁻¹) hm.symm
    have hsz : s = z := by
      have h := moment_update w k s (d (.inl (k, s)))
      rw [← hdu, hmd, hdiff] at h
      unfold z
      rw [h, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hδ, one_smul]
    subst s
    have hdv : d (.inl (k, z)) = v := by
      unfold v
      rw [← hdiff]
      have h : (w (.inl (k, z)))⁻¹ +
          ((d (.inl (k, z)))⁻¹ - (w (.inl (k, z)))⁻¹) = (d (.inl (k, z)))⁻¹ := by abel
      rw [h, inv_inv]
    rw [hdu, hdv]

end RankKernel
