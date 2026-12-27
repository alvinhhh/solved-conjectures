import SevenAnswer

/-! Failure probabilities for repeated independent omissions, with two elementary bounds. -/
namespace SevenCoupons
noncomputable section
open Finset

def uncovered (p : Law) : ℕ → Finset Point → ℝ
  | 0, s => if s.card = 0 then 0 else 1
  | n+1, s => avg p fun x => uncovered p n (s ∩ x.val)

def dominates (q p : Law) : Prop :=
  ∀ n, uncovered q n univ ≤ uncovered p n univ

theorem uncovered_nonneg (p : Law) (hp : Distribution p) (n : ℕ) (s : Finset Point) :
    0 ≤ uncovered p n s := by
  induction n generalizing s with
  | zero => rw [uncovered]; split <;> norm_num
  | succ n ih =>
    rw [uncovered]
    exact avg_pos _ _ hp.nonneg fun _ => ih _

theorem repeat_lower (p : Law) (hp : Distribution p) (x : Triple) (n : ℕ)
    (s : Finset Point) (hs : x.val ⊆ s) : p x ^ n ≤ uncovered p n s := by
  induction n generalizing s with
  | zero =>
    have hd := card_le_card hs
    rw [x.property] at hd
    rw [uncovered,ite_eq_right (by omega),pow_zero]
  | succ n ih =>
    rw [uncovered,pow_succ']
    calc
      _ ≤ p x * uncovered p n (s ∩ x.val) :=
        mul_le_mul_of_nonneg_left (ih _ (subset_inter hs Subset.rfl)) (hp.nonneg x)
      _ ≤ _ := single_le_sum
        (f := fun y : Triple => p y * uncovered p n (s ∩ y.val))
        (fun y _ => mul_nonneg (hp.nonneg y) (uncovered_nonneg p hp n _)) (mem_univ x)

def missed (p : Law) (i : Point) : ℝ := avg p (fun x => has x i)

theorem missed_nonneg (p : Law) (hp : Distribution p) (i : Point) : 0 ≤ missed p i := by
  apply avg_pos _ _ hp.nonneg
  intro x
  unfold has
  split <;> norm_num

theorem union_upper (p : Law) (hp : Distribution p) (n : ℕ) (s : Finset Point) :
    uncovered p n s ≤ ∑ i ∈ s, missed p i ^ n := by
  induction n generalizing s with
  | zero =>
    simp only [uncovered,pow_zero,sum_const,nsmul_eq_mul,mul_one]
    split
    · exact Nat.cast_nonneg _
    · exact_mod_cast (show 1 ≤ s.card by omega)
  | succ n ih =>
    rw [uncovered]
    calc
      _ ≤ avg p (fun x => ∑ i ∈ s, has x i * missed p i ^ n) := by
        apply sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (hp.nonneg x)
        change uncovered p n (s ∩ x.val) ≤ ∑ i ∈ s, has x i * missed p i ^ n
        have he : s ∩ x.val = s.filter (fun i => i ∈ x.val) := by ext i; simp
        refine (ih _).trans_eq ?_
        rw [he,sum_filter]
        exact sum_congr rfl fun i _ => by simp only [has,ite_mul,one_mul,zero_mul]
      _ = _ := by
        rw [avg_sum p s (fun x i => has x i * missed p i ^ n)]
        exact sum_congr rfl fun i _ => by rw [avg_times,pow_succ']; rfl

theorem largest_upper (p : Law) (hp : Distribution p) (n : ℕ) (m : ℝ)
    (h : ∀ i, missed p i ≤ m) : uncovered p n univ ≤ 7 * m ^ n := by
  refine (union_upper p hp n _).trans ?_
  calc
    _ ≤ ∑ _i : Point, m ^ n := sum_le_sum fun i _ =>
       pow_le_pow_left₀ (missed_nonneg p hp i) (h i) n
    _ = _ := by rw [sum_const,all_seven,nsmul_eq_mul]; norm_num

theorem third_failure (p : Law) (hp : Distribution p) :
    uncovered p 3 univ = 1 - cube p omitted := by
  have he : ∀ x y z : Triple,
      uncovered p 0 (x.val ∩ y.val ∩ z.val) = 1 - omitted x y z := by
    intro x y z
    unfold omitted common
    rw [uncovered]
    split <;> norm_num
  change uncovered p (2+1) univ = _
  rw [uncovered]
  change (avg p fun x => avg p fun y => avg p fun z =>
    uncovered p 0 (univ ∩ x.val ∩ y.val ∩ z.val)) = _
  simp only [univ_inter,he,cube,quad,avg_sub,avg_const p hp.total]

theorem isolated_failure_three (p : Law) (hp : Distribution p) (x : Triple) (hi : Isolated p x) :
    uncovered p 3 univ = 1 - 3*p x*(1-p x) := by
  rw [third_failure _ hp, cube_active _ omitted (rotations (cross x)) hp
    (fun a b c ha hb hc => (isolated_events _ x a b c hi ha hb hc).1), cube_rotations]
  unfold cube quad cross
  simp only [avg_const _ hp.total, avg_scale, avg_sub, avg_mass, avg_times]
  ring

end
end SevenCoupons
