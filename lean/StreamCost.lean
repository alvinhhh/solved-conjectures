import RowsPatterns
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! Linear combinations of scattered counts are closed under two operations.
We can add a final letter or multiply by a single letter count, at cost one
extra position. This avoids choosing a polynomial basis for the moments. -/
noncomputable section
namespace BinomialRows.Stream

variable {α : Type*} [LinearOrder α] {k : ℕ}

/-- Sum over prefixes immediately before each occurrence of a letter. -/
def scan (a : α) (f : List α → ℝ) : List α → ℝ
  | [] => 0
  | b :: w => (if a = b then f [] else 0) + scan a (fun v => f (b :: v)) w

theorem scan_snoc (a : α) (f : List α → ℝ) (w : List α) (b : α) :
    scan a f (w ++ [b]) = scan a f w + if a = b then f w else 0 := by
  induction w generalizing f with
  | nil => simp [scan]
  | cons c w ih => simp only [List.cons_append,scan,ih,add_assoc]

def mult (a : α) (v : List α) : ℝ := v.count a

theorem mult_snoc (a b : α) (w : List α) :
    mult a (w ++ [b]) = mult a w + if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst b; simp [mult]
  · simp [mult, h, Ne.symm h]

inductive Span (k : ℕ) : (List α → ℝ) → Prop
  | atom (p : List α) (h : p.length ≤ k) : Span k (fun w => (occ p w : ℝ))
  | add {f g} : Span k f → Span k g → Span k (fun w => f w + g w)
  | smul (c : ℝ) {f} : Span k f → Span k (fun w => c * f w)

variable {f g : List α → ℝ}

theorem Span.agree {v w : List α} (a : Span k f) (h : Equivalent k v w) :
    f v = f w := by
  induction a with
  | atom p hp => dsimp only; rw [h p hp]
  | add _ _ i j => dsimp only; rw [i,j]
  | smul _ _ i => dsimp only; rw [i]

theorem Span.mono {l : ℕ} (a : Span k f) (b : k ≤ l) : Span l f := by
  induction a with
  | atom p hp => exact .atom p (hp.trans b)
  | add _ _ i j => exact .add i j
  | smul x _ i => exact .smul x i

theorem Span.const (c : ℝ) : Span k (fun _ : List α => c) := by
  simpa [occ] using (Span.atom (α := α) (k := k) [] (by simp)).smul c

theorem Span.sub (a : Span k f) (b : Span k g) : Span k (fun w => f w - g w) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using a.add (b.smul (-1))

theorem Span.before (b : α) (a : Span k f) : Span (k+1) (scan b f) := by
  induction a with
  | atom p hp =>
    have eq : scan b (fun w => (occ p w : ℝ)) =
        fun w => (occ (p ++ [b]) w : ℝ) := by
      funext w
      induction w using List.reverseRecOn with
      | nil => cases p <;> simp [scan,occ]
      | append_singleton w c ih =>
        rw [scan_snoc,occ_snoc,ih]
        split <;> simp
    rw [eq]
    exact .atom _ (by simp [hp])
  | @add f g _ _ i j =>
    have eq : scan b (fun w => f w + g w) = fun w => scan b f w + scan b g w := by
      funext w
      induction w using List.reverseRecOn with
      | nil => simp [scan]
      | append_singleton w c ih =>
        simp only [scan_snoc,ih]
        split <;> ring
    rw [eq]
    exact .add i j
  | @smul x f _ i =>
    have eq : scan b (fun w => x * f w) = fun w => x * scan b f w := by
      funext w
      induction w using List.reverseRecOn with
      | nil => simp [scan]
      | append_singleton w c ih =>
        simp only [scan_snoc,ih]
        split <;> ring
    rw [eq]
    exact .smul x i

theorem letter (a : α) : Span 1 (mult a) := by
  unfold mult
  simpa only [occ_one] using (Span.atom (k := 1) [a] le_rfl)

theorem count_atom (a : α) (p : List α) :
    Span (p.length+1) (fun w => (occ p w : ℝ) * mult a w) := by
  induction p using List.reverseRecOn with
  | nil => simpa [occ] using letter a
  | append_singleton p b ih =>
    let u := fun w => (occ (p ++ [b]) w : ℝ)
    let v := fun w => (occ p w : ℝ) * mult a w +
      (if a = b then (1 : ℝ) else 0) * (occ p w : ℝ)
    have su : Span (p ++ [b]).length u := .atom _ le_rfl
    have sv : Span (p ++ [b]).length v := by
      rw [List.length_append,List.length_singleton]
      exact ih.add ((Span.atom p (Nat.le_succ _)).smul _)
    have eq : (fun w => (occ (p ++ [b]) w : ℝ) * mult a w) =
        fun w => scan a u w + scan b v w := by
      funext w
      induction w using List.reverseRecOn with
      | nil => simp [mult,scan]
      | append_singleton w c h =>
        rw [occ_snoc, mult_snoc, scan_snoc, scan_snoc]
        rw [show scan a u w = (occ (p ++ [b]) w : ℝ) * mult a w - scan b v w
          from eq_sub_of_add_eq h.symm]
        dsimp [u,v]
        by_cases e : b = c
        · subst c; by_cases e : a = b <;> simp [e] <;> ring
        · simp only [e,ite_false,Nat.add_zero]
          split <;> ring
    rw [eq]
    exact (su.before a).add (sv.before b)

theorem Span.times (a : α) (b : Span k f) : Span (k+1) (fun w => f w * mult a w) := by
  induction b with
  | atom p h => exact (count_atom a p).mono (Nat.succ_le_succ h)
  | add _ _ i j => simpa only [add_mul] using i.add j
  | smul c _ i => simpa only [mul_assoc] using i.smul c

end BinomialRows.Stream

#print axioms BinomialRows.Stream.scan
#print axioms BinomialRows.Stream.scan_snoc
#print axioms BinomialRows.Stream.mult
#print axioms BinomialRows.Stream.mult_snoc
#print axioms BinomialRows.Stream.Span
#print axioms BinomialRows.Stream.Span.agree
#print axioms BinomialRows.Stream.Span.mono
#print axioms BinomialRows.Stream.Span.const
#print axioms BinomialRows.Stream.Span.sub
#print axioms BinomialRows.Stream.Span.before
#print axioms BinomialRows.Stream.letter
#print axioms BinomialRows.Stream.count_atom
#print axioms BinomialRows.Stream.Span.times
