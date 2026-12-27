import SevenPointCost

/-! A finite construction of the remaining-time potential and its variation. -/
namespace SevenCoupons
noncomputable section
open Finset

def ProperLaw (p : Law) : Prop := ∀ i, 0 < 1 - marginal p i

def advance (p : Law) (c V : Value) (s : Region) : ℝ :=
  if s = ∅ then 0 else
  (c s + avg p (fun x => if s ⊆ x.val then 0 else V (s ∩ x.val))) / (1 - retain p s)

def levels (p : Law) (c : Value) : ℕ → Value
  | 0 => fun _ => 0
  | n+1 => advance p c (levels p c n)

def potential (p : Law) (c : Value) : Value := levels p c 7

theorem level_stable (p : Law) (c : Value) (n : ℕ) (s : Region) (hs : s.card ≤ n) :
    levels p c (n+1) s = levels p c n s := by
  induction n generalizing s with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    simp [levels,advance,he]
  | succ n ih =>
    have he : (fun x : Triple => if s ⊆ x.val then (0:ℝ) else levels p c (n+1) (s ∩ x.val)) =
        (fun x : Triple => if s ⊆ x.val then 0 else levels p c n (s ∩ x.val)) := by
      funext x
      by_cases h : s ⊆ x.val
      · simp [h]
      have ht : (s ∩ x.val).card < s.card := by
        by_contra! hle
        have he := eq_of_subset_of_card_le (inter_subset_left : s ∩ x.val ⊆ s) hle
        exact h (inter_eq_left.mp he)
      rw [ite_eq_right h,ite_eq_right h,ih _ (by omega)]
    change advance p c (levels p c (n+1)) s = advance p c (levels p c n) s
    unfold advance
    rw [he]

theorem potential_eq (p : Law) (c : Value) (s : Region) :
    potential p c s = advance p c (potential p c) s := by
  have hs : s.card ≤ 7 := (card_le_card (subset_univ s)).trans_eq all_seven
  exact (level_stable p c 7 s hs).symm

theorem potential_empty (p : Law) (c : Value) : potential p c ∅ = 0 := by
  rw [potential_eq]
  simp [advance]

theorem retain_small (p : Law) (hp : Distribution p) (h : ProperLaw p)
    (s : Region) (hs : s ≠ ∅) : 0 < 1-retain p s := by
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hs
  have ht : retain p s ≤ marginal p i := by
    unfold retain marginal avg
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (hp.nonneg x)
    by_cases he : s ⊆ x.val
    · simp [keeps,has,he,he hi]
    · simp only [keeps,ite_eq_right he,has]
      split <;> norm_num
  exact (h i).trans_le (sub_le_sub_left ht _)

theorem stay_split (p : Law) (V : Value) (s : Region) :
    transit p V s = V s * retain p s +
      avg p (fun x => if s ⊆ x.val then 0 else V (s ∩ x.val)) := by
  unfold transit retain
  rw [← avg_scale,← avg_add]
  apply congrArg (avg p)
  funext x
  by_cases he : s ⊆ x.val
  · simp [keeps,he,inter_eq_left.mpr he]
  · simp [keeps,he]

theorem potential_loss (p : Law) (hp : Distribution p) (h : ProperLaw p)
    (c : Value) (hc : c ∅ = 0) (s : Region) : loss p (potential p c) s = c s := by
  by_cases hs : s = ∅
  · simp [hs,hc,loss,transit,potential_empty,avg]
  have he := potential_eq p c s
  rw [advance,ite_eq_right hs] at he
  have hr := (eq_div_iff (retain_small p hp h s hs).ne').mp he
  rw [loss,stay_split]
  linarith

theorem built_clock (p : Law) (hp : Distribution p) (h : ProperLaw p) :
    Clock p (potential p indicator) :=
  ⟨hp,potential_empty _ _,potential_loss p hp h indicator indicator_zero⟩

theorem built_second (p : Law) (R : Value) (h : Clock p R) :
    Second p R (potential p R) :=
  ⟨potential_empty _ _,potential_loss p h.valid (marginal_small p R h) R h.empty⟩

theorem mean_isolation (p : Law) (R : Value) (h : Clock p R)
    (hr : R univ ≤ 297/100) (hbest : Best R) : ∃ x, 0 < p x ∧ Isolated p x :=
  clock_isolation p R _ h (built_second p R h) hr hbest

theorem supersolution_regular (p : Law) (hp : Distribution p) (U : Value)
    (he : U ∅ = 0) (hu : ∀ s, indicator s ≤ loss p U s) : ProperLaw p := by
  intro i
  have hm : marginal p i ≤ 1 := by
    calc
      marginal p i ≤ avg p (fun _ => 1) := by
        unfold marginal avg
        apply sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (hp.nonneg x)
        unfold has
        dsimp only
        split <;> norm_num
      _ = _ := avg_const p hp.total _
  by_contra! hf
  have hi : marginal p i = 1 := by linarith
  have hr : ∀ x : Triple, U ({i} ∩ x.val) = U {i} * has x i := by
    intro x
    by_cases hit : i ∈ x.val
    · rw [inter_eq_left.mpr (singleton_subset_iff.mpr hit)]
      simp [has,hit]
    · have hd : ({i} : Region) ∩ x.val = ∅ := by
        ext j
        by_cases hj : j = i <;> simp [hj,hit]
      simp [hd,has,hit,he]
  have ht := hu {i}
  rw [indicator_one _ (singleton_ne_empty _),loss,transit] at ht
  simp only [hr,avg_scale] at ht
  unfold marginal at hi
  rw [hi] at ht
  norm_num at ht

theorem best_of_clocks (R : Value)
    (h : ∀ (p : Law) (W : Value), Clock p W → R univ ≤ W univ) : Best R := by
  intro p U hp he hu
  have hc := built_clock p hp (supersolution_regular p hp U he hu)
  exact (h p _ hc).trans (comparison p _ hc _ U
    (by rw [hc.empty,he]) (fun t => (hc.recurs t).trans_le (hu t)) univ)

end
end SevenCoupons
