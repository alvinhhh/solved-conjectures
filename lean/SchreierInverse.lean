import SchreierDiff
import SchreierResidues

/-! The reverse transformation from equality to inequality counts. -/
namespace SchreierCount
open Finset

/-- The reverse formula uses at most p+q-1 forward steps for reduced parameters. -/
def recover (p q : ℕ) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  f n + diff (q-1) f (n+p) +
    ∑ j ∈ range (q-1), diff j f (n+1+p*(j+1)/q)

variable {p q n : ℕ}

/-- The j-th difference picks out slack pj mod q, at a compensating shift. -/
theorem exact_slack (hp : 0 < p) (hq : 0 < q) (j m : ℕ) :
    diff j (maximal p q) (m+1+p*j/q) =
      count p q (p*j%q) (m+1) - count p q (p*j%q+1) (m+1) := by
  have h := Nat.div_add_mod (p*j) q
  have hr := Nat.mod_lt (p*j) hq
  generalize p*j/q = a at h ⊢
  generalize p*j%q = r at h hr ⊢
  have hm : 1 + p*j ≤ q * (m+1+a) := by
    rw [Nat.mul_add, Nat.mul_succ]
    omega
  rw [diff_maximal hp hm, ← h, Nat.add_assoc (q*a) r 1, translate hp, translate hp]

private lemma telescope (f : ℕ → ℤ) (t : ℕ) :
    (∑ j ∈ range t, (f j - f (j+1))) = f 0 - f t := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, ih]; ring

private def part (p q j m : ℕ) : ℤ :=
  diff j (maximal p q) (m+1+p*j/q)

private theorem parts_sum (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q) :
    (fun m => ∑ j ∈ range q, part p q j m) = diff 1 (ordinary p q) := by
  funext m
  change (∑ j ∈ range q, part p q j m) =
    ordinary p q (m+1) - ordinary p q m
  let f := fun r => count p q r (m+1)
  calc
    _ = ∑ j ∈ range q, (f (p*j%q) - f (p*j%q+1)) :=
      sum_congr rfl (fun j _ => exact_slack hp hq j m)
    _ = ∑ j ∈ range q, (f j - f (j+1)) :=
      residue_sum hc (fun r => f r - f (r+1))
    _ = f 0 - f q := telescope f q
    _ = _ := by
      have he := translate (q := q) (a := 1) (n := m) (r := 0) hp
      rw [Nat.mul_one, Nat.add_zero] at he
      exact congrArg (f 0 - ·) he

private theorem reduce_succ (hp : 0 < p) (hq : 0 < q) (j : ℕ) :
    diff (q-1) (part p q (j+1)) (n+p) =
      diff j (maximal p q) (n+1+p*(j+1)/q) := by
  let a := 1+p*(j+1)/q
  have hfun : part p q (j+1) = fun m => diff (j+1) (maximal p q) (m+a) := by
    funext m; simp only [part, a, Nat.add_assoc]
  rw [hfun, diff_shift, diff_add, show q-1+(j+1) = j+q by omega,
      show n+p+a = n+a+p by omega, ← diff_add, ← diff_shift]
  change diff j (fun m => diff q (maximal p q) (m+p)) (n+a) = _
  rw [show n+1+p*(j+1)/q = n+a by dsimp [a]; omega]
  apply diff_congr
  intro m hm
  apply recurrence_maximal hp hq
  exact lt_of_lt_of_le (Nat.add_pos_right n (Nat.add_pos_left Nat.one_pos _)) hm

private theorem reduce_zero (hp : 0 < p) (hq : 0 < q) (hn : 0 < n) :
    diff (q-1) (part p q 0) (n+p) =
      maximal p q n + diff (q-1) (maximal p q) (n+p) := by
  have hfun : part p q 0 = fun m => maximal p q (m+1) := by
    funext m; simp [part, diff]
  rw [hfun, diff_shift]
  have he : diff (q-1+1) (maximal p q) (n+p) = maximal p q n := by
    rw [Nat.sub_add_cancel hq, recurrence_maximal hp hq hn]
  rw [diff] at he
  omega

private lemma split_zero (f : ℕ → ℤ) (hq : 0 < q) :
    (∑ j ∈ range q, f j) = f 0 + ∑ j ∈ range (q-1), f (j+1) := by
  cases q with
  | zero => omega
  | succ k => rw [sum_range_succ', add_comm]; rfl

theorem inverse (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q) (hn : 0 < n) :
    ordinary p q n = recover p q (maximal p q) n := by
  have he := congrArg (fun f => diff (q-1) f (n+p)) (parts_sum hp hq hc)
  rw [diff_sum, diff_add, Nat.sub_add_cancel hq, recurrence_ordinary hp] at he
  rw [← he, split_zero _ hq, reduce_zero hp hq hn, recover]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => reduce_succ hp hq j)

end SchreierCount
