import RecordInversion

/-! A recursion by deleting the subtree rooted at the greatest label.
At index n, normalized k gives the count divided by n!. -/
noncomputable section
open Finset
namespace ForestPeak

def seed : Seq := fun i => if i = 0 then 1 else 0
def tip : Seq
  | 0 => 0
  | i+1 => seed i

def planted : Seq
  | 0 => 0
  | i+1 => et ((i : ℝ)+1) i / ((i : ℝ)+1)

def choices (f : Seq) : Seq := fun i => theta f i + f i

def normalized : ℕ → Seq
  | 0 => seed
  | k+1 => fun n => prodSeq planted (choices (normalized k)) n / n

def reduced (k : ℕ) : Seq := warp 0 (normalized k)

theorem prod_tip (f : Seq) (n : ℕ) : prodSeq tip f (n+1) = f n := by
  have he : tailSeq tip = seed := by funext i; rfl
  have hz : tailSeq seed = fun _ => 0 := by funext i; simp [tailSeq, seed]
  rw [prod_head, tip, he, zero_mul, zero_add, ← prodSeq, prod_head, hz]
  simp [seed, conv]

theorem theta_planted : theta planted = unroll tip := by
  funext n
  cases n with
  | zero => simp [theta, unroll, prod_head, tip]
  | succ n =>
    rw [theta, planted, unroll, prod_tip, Nat.cast_succ, mul_div_cancel₀ _ (by positivity)]

theorem warp_planted : warp 0 planted = tip := by
  have h : theta (warp 0 planted) = tip :=
    unroll_injective ((unroll_warp planted).trans theta_planted)
  funext n
  cases n with
  | zero => rw [warp_zero]; rfl
  | succ n =>
    have e := congrFun h (n+1)
    unfold theta at e
    cases n with
    | zero => simpa using e
    | succ n =>
      have hz : tip (n+1+1) = 0 := by simp [tip, seed]
      rw [hz] at e ⊢
      exact (mul_eq_zero.mp e).resolve_left (by positivity)

theorem normalized_zero (k : ℕ) : normalized (k+1) 0 = 0 := by simp [normalized]

theorem normalized_law (k : ℕ) :
    theta (normalized (k+1)) = prodSeq planted (choices (normalized k)) := by
  funext n
  cases n with
  | zero => simp [theta, prod_head, planted]
  | succ n => rw [theta, normalized, mul_div_cancel₀ _ (by positivity)]

theorem reduced_zero (k : ℕ) : reduced (k+1) 0 = 0 := by
  rw [reduced, warp_zero, normalized_zero]

theorem reduced_base (n : ℕ) : reduced 0 n = seed n := by
  rw [reduced, normalized, warp, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · cases n <;> simp [seed, et]
  intro i _ hi
  simp [seed, hi]

theorem diff_sum (f g : Seq) (n : ℕ) :
    diff (fun i => f i + g i) n = diff f n + diff g n := by
  cases n with
  | zero => rfl
  | succ n => simp only [diff]; ring

theorem diff_tip (f : Seq) (n : ℕ) : diff (prodSeq tip f) (n+1) = diff f n := by
  cases n with
  | zero => rw [diff, diff, prod_tip, prod_head, tip, conv_zero, zero_mul, add_zero, sub_zero]
  | succ n => rw [diff, prod_tip, prod_tip, diff]

theorem reduced_law (k n : ℕ) :
    ((n : ℝ)+1)*reduced (k+1) (n+1) = (n : ℝ)*reduced k n + diff (reduced k) n := by
  have hw : warp 0 (theta (normalized (k+1))) =
      prodSeq tip (warp 0 (choices (normalized k))) := by
    rw [normalized_law, show tip = warp 0 planted from warp_planted.symm]
    exact funext fun i => by rw [warp_product, zero_add]
  have hc : warp 0 (choices (normalized k)) =
      fun i => warp 0 (theta (normalized k)) i + reduced k i := by
    exact funext (warp_sum 0 _ _)
  rw [← Nat.cast_succ, reduced, ← theta, theta_warp, hw, diff_tip, hc, diff_sum,
    ← theta_warp]
  rfl

end ForestPeak
