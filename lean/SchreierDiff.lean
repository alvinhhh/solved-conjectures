import SchreierStep
import SchreierTranslate

/-! Finite forward differences of threshold counts. -/
namespace SchreierCount
open Finset

def diff : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, n => f n
  | k+1, f, n => diff k f (n+1) - diff k f n

theorem diff_congr {f g : ℕ → ℤ} (k : ℕ) {n : ℕ} (h : ∀ m ≥ n, f m = g m) :
    diff k f n = diff k g n := by
  induction k generalizing n with
  | zero => exact h n le_rfl
  | succ k ih =>
    simp only [diff]
    exact congrArg₂ (· - ·) (ih fun m hm => h m (by omega)) (ih h)

theorem diff_sub (k : ℕ) (f g : ℕ → ℤ) (n : ℕ) :
    diff k (fun m => f m - g m) n = diff k f n - diff k g n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [diff, ih]; ring

theorem diff_shift (k : ℕ) (f : ℕ → ℤ) (n a : ℕ) :
    diff k (fun m => f (m+a)) n = diff k f (n+a) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [diff, ih, show n+1+a = n+a+1 by omega]

theorem diff_add (k j : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    diff k (diff j f) n = diff (k+j) f n := by
  induction k generalizing n with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [show k+1+j = k+j+1 by omega]
    simp only [diff, ih]

theorem diff_sum (k t : ℕ) (f : ℕ → ℕ → ℤ) (n : ℕ) :
    diff k (fun m => ∑ j ∈ range t, f j m) n =
      ∑ j ∈ range t, diff k (f j) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [diff, ih, sum_sub_distrib]

variable {p q n r j a : ℕ}

/-- The threshold condition handles the singleton case at every step. -/
theorem diff_count (hp : 0 < p) (hn : r + p*j ≤ q*n) :
    diff j (count p q r) n = count p q (r + p*j) n := by
  induction j generalizing n with
  | zero => simp [diff]
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at hn ⊢
    rw [diff, ih (by rw [Nat.mul_succ]; omega), ih (by omega), step hp hn]
    ring

theorem shifted (hp : 0 < p) (hn : r ≤ q*n) (he : p*j = q*a + r) :
    diff j (ordinary p q) (n+a) = count p q r n := by
  unfold ordinary
  rw [diff_count hp (by rw [Nat.mul_add]; omega), Nat.zero_add, he, translate hp]

theorem one_step (hp : 0 < p) (hq : 0 < q) (hn : 0 < n)
    (he : p*j = q*a + 1) :
    maximal p q n = ordinary p q n - diff j (ordinary p q) (n+a) := by
  rw [maximal_eq, shifted hp (Nat.mul_pos hq hn) he]

theorem diff_maximal (hp : 0 < p) (hs : 1 + p*j ≤ q*n) :
    diff j (maximal p q) n = count p q (p*j) n - count p q (p*j+1) n := by
  have h : maximal p q = fun m => count p q 0 m - count p q 1 m :=
    funext (maximal_eq p q)
  rw [h, diff_sub, diff_count hp (by omega), diff_count hp hs, Nat.zero_add, Nat.add_comm 1]

theorem recurrence_ordinary (hp : 0 < p) :
    diff q (ordinary p q) (n+p) = ordinary p q n := by
  exact shifted (r := 0) hp (Nat.zero_le _) (by rw [Nat.add_zero, Nat.mul_comm])

theorem recurrence_maximal (hp : 0 < p) (hq : 0 < q) (hn : 0 < n) :
    diff q (maximal p q) (n+p) = maximal p q n := by
  have h := Nat.mul_pos hq hn
  rw [diff_maximal hp (by rw [Nat.mul_add, Nat.mul_comm p q]; omega), maximal_eq,
    Nat.mul_comm p q, translate hp]
  have he := translate (q := q) (a := p) (r := 0) (n := n) hp
  rw [Nat.add_zero] at he
  rw [he]
  rfl

end SchreierCount
