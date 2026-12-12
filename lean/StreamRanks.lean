import StreamCost
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! A polynomial cost fixes the number of copies of a given letter before
each occurrence of the reference letter. The constant term at each position
is allowed to be arbitrary, since only the number of reference letters enters. -/
noncomputable section
namespace BinomialRows.Stream

open Finset

variable {α : Type*} [LinearOrder α] {w v : List α} {d : ℕ}

def Follows (z a : α) (R : ℕ → ℕ) (w : List α) : Prop :=
  ∀ u v, w = u ++ z :: v → u.count a = R (u.count z)

private theorem scan_nonneg (z : α) (f : List α → ℝ) (h : ∀ x, 0 ≤ f x) (w : List α) :
    0 ≤ scan z f w := by
  induction w generalizing f with
  | nil => simp [scan]
  | cons b w ih =>
    rw [scan]
    exact add_nonneg (by split <;> simp [h]) (ih _ (fun _ => h _))

private theorem scan_zero (z : α) (f : List α → ℝ) (h : ∀ x, 0 ≤ f x) (w : List α) :
    scan z f w = 0 ↔ ∀ u v, w = u ++ z :: v → f u = 0 := by
  induction w generalizing f with
  | nil =>
    simp only [scan,true_iff]
    intro u v hv
    cases u <;> cases hv
  | cons b w ih =>
    let g : List α → ℝ := fun x => f (b :: x)
    have hg : ∀ x, 0 ≤ g x := fun _ => h _
    rw [scan,add_eq_zero_iff_of_nonneg (by split <;> simp [h]) (scan_nonneg z g hg w),
        ih _ hg]
    constructor
    · rintro ⟨he,ht⟩ (_ | u) v hv
      · simp only [List.nil_append,List.cons.injEq] at hv
        simpa only [← hv.1,ite_true] using he
      · obtain ⟨rfl,rfl⟩ := List.cons.inj hv
        exact ht _ _ rfl
    · intro H
      refine ⟨?_,fun u v e => H (b :: u) v (by rw [List.cons_append,e])⟩
      split
      · rename_i hb; subst b; exact H [] w rfl
      · rfl

theorem scan_sub (z : α) (f g : List α → ℝ) (w : List α) :
    scan z (fun u => f u - g u) w = scan z f w - scan z g w := by
  induction w using List.reverseRecOn with
  | nil => simp [scan]
  | append_singleton w b ih =>
    simp only [scan_snoc,ih]
    split <;> ring

theorem scan_index (z : α) (g : ℕ → ℝ) (w : List α) :
    scan z (fun u => g (u.count z)) w = ∑ i ∈ range (w.count z), g i := by
  induction w using List.reverseRecOn with
  | nil => simp [scan]
  | append_singleton w a ih =>
    by_cases e : z = a
    · subst a; simp [scan_snoc,ih,sum_range_succ]
    · simp [scan_snoc,ih,e,Ne.symm e]

def energy (x : ℝ) (m : ℝ) := m * m + m - 2 * (x * m)

theorem best {x : ℝ} {a : ℕ} (lo : (a : ℝ) < x) (hi : x < a + 1) (m : ℕ) :
    0 ≤ energy x m - energy x a ∧ (energy x m - energy x a = 0 ↔ m = a) := by
  by_cases e : m = a
  · simp [e]
  suffices p : 0 < energy x m - energy x a from ⟨p.le,iff_of_false p.ne' e⟩
  rw [show energy x m - energy x a =
    ((m : ℝ)-a)*((m : ℝ)+a+1-2*x) by unfold energy; ring]
  rcases lt_or_gt_of_ne e with h|h
  · have : (m : ℝ)+1 ≤ a := by exact_mod_cast (show m+1 ≤ a from h)
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · have : (a : ℝ)+1 ≤ m := by exact_mod_cast (show a+1 ≤ m from h)
    exact mul_pos (by linarith) (by linarith)

theorem recover (z a : α) (R : ℕ → ℕ) (f : ℕ → ℝ) (hd : 1 ≤ d)
    (hf : Span d (fun u : List α => f (u.count z)))
    (lo : ∀ i, (R i : ℝ) < f i) (hi : ∀ i, f i < R i + 1)
    (h : Equivalent (d+2) v w) (hw : Follows z a R w) : Follows z a R v := by
  let E : List α → ℝ := fun u => energy (f (u.count z)) (mult a u)
  let G : ℕ → ℝ := fun i => energy (f i) (R i)
  let L : List α → ℝ := fun u => E u - G (u.count z)
  have mem : Span (d+1) E :=
    (((letter a).times a).mono (Nat.succ_le_succ hd) |>.add
      ((letter a).mono (by omega))).sub ((hf.times a).smul 2)
  have pos (u : List α) : 0 ≤ L u := (best (lo _) (hi _) (u.count a)).1
  have test (x : List α) : scan z L x = 0 ↔ Follows z a R x := by
    rw [scan_zero z L pos x]
    exact forall_congr' fun u => forall_congr' fun _ => forall_congr' fun _ =>
      (best (lo (u.count z)) (hi _) (u.count a)).2
  have he : v.count z = w.count z := by
    rw [← occ_one,← occ_one]; exact h [z] (by simp)
  apply (test v).mp
  have eq : scan z L v = scan z L w := by
    dsimp only [L]
    rw [scan_sub z E (fun u => G (u.count z)),scan_sub z E (fun u => G (u.count z)),
      (mem.before z).agree h,scan_index,scan_index,he]
  exact eq.trans ((test w).mpr hw)

end BinomialRows.Stream

#print axioms BinomialRows.Stream.Follows
#print axioms BinomialRows.Stream.scan_sub
#print axioms BinomialRows.Stream.scan_index
#print axioms BinomialRows.Stream.energy
#print axioms BinomialRows.Stream.best
#print axioms BinomialRows.Stream.recover
