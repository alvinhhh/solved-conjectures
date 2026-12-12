import NormBasic

namespace InfinityGap
open Finset
variable {ι : Type*} [Fintype ι] {w : ι → ℕ} {p W : ℕ}

/-- Transfer weight from a coordinate above the cap to one with room for
a whole exchange. Each transfer strictly decreases the total excess. -/
theorem balance (hw : ∀ i, 0 < w i) (hW : ∀ i, w i ≤ W) (z : ι → ℕ)
    (h : mass w z ≤ size w * (p-W)) :
    ∃ y : ι → ℕ, mass w y = mass w z ∧ ∀ i, y i ≤ p := by
  classical
  generalize hn : (∑ i, (z i - p)) = n
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    by_cases hb : ∀ i, z i ≤ p
    · exact ⟨z, rfl, hb⟩
    obtain ⟨i, hi⟩ := not_forall.mp hb
    have hroom : ∃ j, z j < p - W := by
      by_contra hfull
      have hlt : size w * (p - W) < mass w z := by
        unfold size mass
        rw [sum_mul]
        refine sum_lt_sum (fun k _ => Nat.mul_le_mul_left _ ?_) ⟨i, mem_univ i, ?_⟩
        · exact Nat.le_of_not_gt fun hk => hfull ⟨k, hk⟩
        · exact Nat.mul_lt_mul_of_pos_left (by omega) (hw i)
      exact (not_lt_of_ge h) hlt
    obtain ⟨j, hj⟩ := hroom
    have hij : i ≠ j := by
      intro he
      subst j
      omega
    have htake : w j ≤ z i := by have := hW j; omega
    have hput : z j + w i ≤ p := by have := hW i; omega
    let t := fun k => if k = i then z k - w j else if k = j then z k + w i else z k
    have hmass : mass w t = mass w z := by
      have hterm (k : ι) :
          w k * t k + (if k = i then w i * w j else 0) =
          w k * z k + (if k = j then w i * w j else 0) := by
        by_cases hki : k = i
        · subst k
          simp [t, hij, ← Nat.mul_add, Nat.sub_add_cancel htake]
        by_cases hkj : k = j
        · subst k
          simp [t, hij.symm, Nat.mul_add, Nat.mul_comm (w j) (w i)]
        simp [t, hki, hkj]
      have heq := sum_congr (show (univ : Finset ι) = univ from rfl) (fun k _ => hterm k)
      simpa [sum_add_distrib, mass] using heq
    have hdec : (∑ k, (t k - p)) < n := by
      rw [← hn]
      refine sum_lt_sum ?_ ⟨i, mem_univ i, ?_⟩
      · intro k _
        by_cases hki : k = i
        · subst k
          simp only [t, ite_eq_left rfl]
          omega
        by_cases hkj : k = j
        · subst k
          simp [t, hij.symm, Nat.sub_eq_zero_of_le hput]
        simp [t, hki, hkj]
      · simp only [t, ite_eq_left rfl]
        have := hw j
        omega
    obtain ⟨y, hy, hcap⟩ := ih _ hdec t (hmass.trans_le h) rfl
    exact ⟨y, hy.trans hmass, hcap⟩

end InfinityGap
