import DyadicMoments
import DyadicGeometry
import Mathlib.Data.Set.Finite.Basic

/-! The unused positive-mass atom gives strictness even if a pair
attains the comparison bound exactly. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace DyadicMeans

variable {m k : ℕ} {p : ℕ → ℝ} {a : Code m}

theorem missed (a : Code m) (n : ℕ) : ∃ i, n < i ∧ 0 < nearest a i := by
  obtain ⟨q, hq⟩ := exists_nat_gt (Finset.univ.sup' Finset.univ_nonempty a)
  let i := n + q + 1
  refine ⟨i, by dsimp only [i]; omega, ?_⟩
  obtain ⟨j, hj⟩ := nearest_attains a i
  have hc : a j < (q : ℝ) := lt_of_le_of_lt (Finset.le_sup' a (Finset.mem_univ j)) hq
  have hx : a j < x i := by
    have hqi : (q : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show q ≤ i by dsimp [i]; omega)
    unfold x
    linarith
  rw [hj]
  exact sq_pos_of_pos (sub_pos.mpr hx)

theorem pair_strict (ht : Tail k p) (hp : ∀ i, 0 < p i) (a : Code m) (i : ℕ) :
    p i * nearest a i + p (i+1) * nearest a (i+1) < cost p a := by
  obtain ⟨l, hl, he⟩ := missed a (i+1)
  have hs := (sums ht hp a).sum_le_tsum ({i, i+1, l} : Finset ℕ)
    (fun j _ => mul_nonneg (hp j).le (nearest_nonneg a j))
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_singleton] at hs
  unfold cost
  linarith only [hs, mul_pos (hp l) he]

private theorem move_center
    (ht : Tail k p) (hp : ∀ i, 0 < p i) (hb : Best p a)
    {g : ℕ → Fin (m+1)} (hg : ∀ i, nearest a i = (x i - a (g i))^2)
    (j : Fin (m+1)) (i : ℕ) (hm : ∀ l, g l = j → l = i) :
    nearest a i = 0 := by
  let b := Function.update a j (x i)
  have hz : nearest b i ≤ 0 := by
    simpa [b] using nearest_le b i j
  have hle (l : ℕ) : nearest b l ≤ nearest a l := by
    by_cases he : g l = j
    · rw [hm l he]
      exact hz.trans (nearest_nonneg a i)
    · rw [hg l]
      simpa only [b, Function.update_of_ne he] using nearest_le b l (g l)
  by_contra hne
  have hlt := hz.trans_lt (lt_of_le_of_ne (nearest_nonneg a i) (Ne.symm hne))
  exact (hb b).not_gt (Summable.tsum_lt_tsum
    (fun l => mul_le_mul_of_nonneg_left (hle l) (hp l).le)
    (mul_lt_mul_of_pos_left hlt (hp i)) (sums ht hp b) (sums ht hp a))

theorem all_used (ht : Tail k p) (hp : ∀ i, 0 < p i) (hb : Best p a)
    {g : ℕ → Fin (m+1)} (hg : ∀ i, nearest a i = (x i - a (g i))^2) :
    Function.Surjective g := by
  intro j
  obtain ⟨i, _, hi⟩ := missed a 0
  by_contra hn
  have hz := move_center ht hp hb hg j i
    (fun l he => False.elim (hn ⟨l, he⟩))
  exact hi.ne' hz

theorem prefix_of_bound (ht : Tail k p) (hp : ∀ i, 0 < p i) (hb : Best p a)
    (ha : StrictMono a) {D : ℝ} (hd : cost p a ≤ D)
    (hpair : ∀ i : ℕ, i+2 < m → ∀ z : ℝ,
      D ≤ p i * (x i-z)^2 + p (i+1) * (x (i+1)-z)^2) :
    ∀ j : Fin (m+1), j.val+2 < m → a j = x j.val := by
  choose g hg using nearest_attains a
  have hdiff (i : ℕ) (hi : i+2 < m) : g i ≠ g (i+1) := by
    intro he
    have hlt := (pair_strict ht hp a i).trans_le hd
    rw [hg i, hg (i+1), he] at hlt
    exact (hpair i hi (a (g (i+1)))).not_gt hlt
  intro j hj
  have hu := singleton (choices_mono ha hg) (all_used ht hp hb hg) hdiff j hj
  have hz := move_center ht hp hb hg j j.val (fun l => (hu l).mp)
  rw [hg j.val, (hu j.val).mpr rfl] at hz
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hz)).symm

#print axioms missed
#print axioms pair_strict
#print axioms all_used
#print axioms prefix_of_bound
end DyadicMeans
