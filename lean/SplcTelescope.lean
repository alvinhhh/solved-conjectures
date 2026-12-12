import SplcMap

/-! Prefix sums and capped amounts on a sorted grid. -/
namespace SplcMarket

theorem increments_prefix {A : Type} [AddCommGroup A] (F : ℕ → A)
    {n m : ℕ} (hm : m ≤ n) :
    (∑ k : Fin n with k.val < m, (F (k.val+1) - F k.val)) = F m - F 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    let u : Fin n := ⟨m,hm⟩
    have hs : (Finset.univ.filter fun k : Fin n => k.val < m+1) =
        insert u (Finset.univ.filter fun k : Fin n => k.val < m) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,Finset.mem_insert,
        Fin.ext_iff, show u.val = m from rfl]
      omega
    have hu : u ∉ Finset.univ.filter (fun k : Fin n => k.val < m) := by
      simp [u]
    rw [hs,Finset.sum_insert hu,ih (by omega)]
    exact sub_add_sub_cancel _ _ _

theorem increments {A : Type} [AddCommGroup A] (F : ℕ → A) (n : ℕ) :
    (∑ k : Fin n, (F (k.val+1) - F k.val)) = F n - F 0 := by
  have he : (Finset.univ.filter fun k : Fin n => k.val < n) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  simpa only [he] using increments_prefix F (le_refl n)

theorem levels_front (F : ℕ → ℝ) (hF : Monotone F) (hz : F 0 = 0)
    {n : ℕ} (x : ℝ) (k : Fin n) :
    front (fun r : Fin n => F (r.val+1) - F r.val) x k =
      min x (F (k.val+1)) - min x (F k.val) := by
  unfold front
  have hs : Finset.univ.filter (fun r : Fin n => r < k) =
      Finset.univ.filter (fun r : Fin n => r.val < k.val) := rfl
  rw [hs,increments_prefix F k.isLt.le,hz,sub_zero]
  have ha := hF (Nat.le_succ k.val)
  rcases le_total x (F k.val) with hlo | hlo
  · rw [min_eq_left hlo, min_eq_left (hlo.trans ha),sub_self,
      max_eq_right (sub_nonpos.mpr hlo),min_eq_right (sub_nonneg.mpr ha)]
  · rw [min_eq_right hlo,max_eq_left (sub_nonneg.mpr hlo)]
    rcases le_total x (F (k.val+1)) with hi | hi
    · rw [min_eq_left hi,min_eq_right (sub_le_sub hi le_rfl)]
    · rw [min_eq_right hi,min_eq_left (sub_le_sub hi le_rfl)]

theorem levels_capped (F : ℕ → ℝ) (hF : Monotone F) (hz : F 0 = 0)
    {n : ℕ} {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (ht : b ≤ F n)
    (hit : ∃ a, F a = b) :
    (∑ k : Fin n, if F (k.val+1) ≤ b then
      front (fun r : Fin n => F (r.val+1) - F r.val) x k else 0) = min x b := by
  let f := fun a => min x (min (F a) b)
  have step (k : Fin n) : (if F (k.val+1) ≤ b then
      front (fun r : Fin n => F (r.val+1) - F r.val) x k else 0) =
      f (k.val+1) - f k.val := by
    unfold f
    split
    · rename_i h
      rw [min_eq_left h,min_eq_left ((hF (Nat.le_succ k.val)).trans h)]
      exact levels_front F hF hz x k
    · rename_i h
      obtain ⟨a,ha⟩ := hit
      have hu : a ≤ k.val := by
        by_contra! hl
        exact h ((hF hl).trans_eq ha)
      have hu' : b ≤ F k.val := ha ▸ hF hu
      rw [min_eq_right (le_of_not_ge h),min_eq_right hu',sub_self]
  rw [Finset.sum_congr rfl (fun k _ => step k),increments]
  simp only [f,hz,min_eq_right ht,min_eq_left hb,min_eq_right hx,sub_zero]

end SplcMarket

#print axioms SplcMarket.increments_prefix
#print axioms SplcMarket.increments
#print axioms SplcMarket.levels_front
#print axioms SplcMarket.levels_capped
