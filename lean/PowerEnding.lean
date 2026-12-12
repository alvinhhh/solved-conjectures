import PowerTail

namespace RationalPower.Balance

def Ending (H N A D : ℕ) (cost : ℕ → ℝ) : Prop :=
  (∀ j ∈ Finset.Ico H N, cost j ≤ 0) ∨
  (∃ p : ℕ, p ≤ D ∧ ∀ j ∈ Finset.Ico H N, cost j ≤ if j < A then charge j p else 0) ∨
  (∃ K p : ℕ, H ≤ K ∧ 2 * K ≤ A + H ∧ p ≤ H ∧ ∀ j ∈ Finset.Ico H N,
    cost j ≤ if j < K then (H : ℝ) else if j < A + H - K then charge j p else 0)

private lemma cut_cost {a b n : ℕ} (hab : a ≤ b) (hbn : b ≤ n) (cost g : ℕ → ℝ)
    (h : ∀ j ∈ Finset.Ico a n, cost j ≤ if j < b then g j else 0) :
    isum a n cost ≤ isum a b g := by
  have hleft : isum a b cost ≤ isum a b g := by
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hj
    simpa only [ite_eq_left hu] using h j (Finset.mem_Ico.mpr ⟨hl, hu.trans_le hbn⟩)
  have hright : isum b n cost ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hj
    simpa only [ite_eq_right (not_lt.mpr hl)] using h j (Finset.mem_Ico.mpr ⟨hab.trans hl, hu⟩)
  rw [isum_split hab hbn]
  exact (add_le_add hleft hright).trans_eq (add_zero _)

private lemma sole_charge {H A p : ℕ} (hh : H ≤ A) (hp : 2 * p ≤ A) :
    isum H A (fun j => charge j p) ≤ (p : ℝ) * A - 3 / 2 * (p : ℝ) ^ 2 := by
  have h0 : 0 ≤ isum 0 H (fun j => charge j p) := by
    apply Finset.sum_nonneg
    intro j _
    exact le_min (Nat.cast_nonneg p) (le_max_left _ _)
  have hp0 : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  have hp' : 2 * (p : ℝ) ≤ (A : ℝ) := by exact_mod_cast hp
  have h := sum_charge (Nat.zero_le A) p
  rw [isum_split (Nat.zero_le H) hh] at h
  unfold energy pos at h
  rw [Nat.cast_zero, max_eq_right (show 0 ≤ (A : ℝ) - p by linarith only [hp0, hp']),
    max_eq_right (sub_nonneg.mpr hp'), max_eq_left (show (0 : ℝ) - p ≤ 0 by linarith only [hp0]),
    max_eq_left (show (0 : ℝ) - 2 * p ≤ 0 by linarith only [hp0])] at h
  linarith only [h0, h]

theorem ending {H N A D : ℕ} (hh : H ≤ D) (ha : 2 * D ≤ A) (hn : A ≤ N)
    (cost : ℕ → ℝ) (h : Ending H N A D cost) :
    ∃ t : ℕ, t ≤ D ∧ isum H N cost ≤ (t : ℝ) * A - 3 / 2 * (t : ℝ) ^ 2 := by
  rcases h with hzero | ⟨p, hp, hsingle⟩ | ⟨K, p, hk, hcap, hp, hpair⟩
  · refine ⟨0, Nat.zero_le D, ?_⟩
    simpa using (show isum H N cost ≤ 0 from Finset.sum_nonpos hzero)
  · have hHA : H ≤ A := by omega
    exact ⟨p, hp, (cut_cost hHA hn cost (fun j => charge j p) hsingle).trans
      (sole_charge hHA (by omega))⟩
  · obtain ⟨t, ht, hbound⟩ := reflected_tail (by omega : 2 * H ≤ A) hk hcap hp
    have hKN : K ≤ N := by omega
    have hleft : isum H K cost ≤ (H : ℝ) * ((K : ℝ) - H) := by
      calc
        _ ≤ isum H K (fun _ => (H : ℝ)) := by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hj
          simpa only [ite_eq_left hu] using hpair j (Finset.mem_Ico.mpr ⟨hl, hu.trans_le hKN⟩)
        _ = _ := by simp [isum, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hk, mul_comm]
    have hright : isum K N cost ≤ isum K (A + H - K) (fun j => charge j p) := by
      apply cut_cost (by omega) (by omega)
      intro j hj
      obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hj
      simpa only [ite_eq_right (not_lt.mpr hl)] using
        hpair j (Finset.mem_Ico.mpr ⟨hk.trans hl, hu⟩)
    refine ⟨t, ht.trans hh, ?_⟩
    rw [isum_split hk hKN]
    exact (add_le_add hleft hright).trans hbound

end RationalPower.Balance
