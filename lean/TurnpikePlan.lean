import TurnpikeBands

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace ServiceTurnpike

/-- Run until the first long result or until the stop after `r` short results.
The argument `s` is the number of tests that will remain at the stop. -/
def shortRun (p : ℝ) (V : ℕ → ℕ → ℝ) (l s : ℕ) (v : ℝ) : ℕ → ℝ
  | 0 => v
  | r+1 => p * shortRun p V l s v r + (1-p) * V (s+r) (l+1)

/-- The plan uses whole slots with prespecified test counts. It switches to
`V` at the first slot boundary with one or more long results. -/
def scheduled (p : ℝ) (V : ℕ → ℕ → ℝ) (l s : ℕ) (v : ℝ) : List ℕ → ℝ
  | [] => v
  | b :: bs =>
    batch p (fun i => if i = l then scheduled p V l s v bs else V (s+bs.sum) i) b l

variable {m H l j n s : ℕ} {p v : ℝ} {M : ℕ → ℕ → ℝ} {z : ℕ → ℝ}

local notation "R" => relax m H p M z

theorem shortRun_add (V : ℕ → ℕ → ℝ) (r b : ℕ) :
    shortRun p V l s v (r+b) =
      shortRun p V l (s+r) (shortRun p V l s v r) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ, shortRun, ih, shortRun, Nat.add_assoc]

/-- After the first long, the unexposed part of its slot has the forced value. -/
theorem after_long (h : l < j) (hs : band m H l ≤ s) (b : ℕ) :
    batch p (fun i => if i = l then v else R s i) b j = R (s+b) j := by
  induction b generalizing j with
  | zero => simp only [batch, ite_eq_right (Nat.ne_of_gt h), Nat.add_zero]
  | succ b ih =>
    have far : m ≤ j ∨ band m H j + m ≤ s+b+1 := by
      by_cases hj : j < m
      · have step := surprise (H := H) h hj
        omega
      · omega
    simp only [batch]
    rw [← Nat.add_assoc s b 1, forced far, ih h, ih (j := j+1) (by omega)]

theorem first_long (hs : band m H l ≤ s) (b : ℕ) :
    batch p (fun i => if i = l then v else R s i) b l =
      shortRun p R l s v b := by
  induction b with
  | zero => simp [batch, shortRun]
  | succ b ih =>
    simp only [batch]
    rw [ih, after_long (Nat.lt_succ_self l) hs, shortRun]

theorem scheduled_eq (hs : band m H l ≤ s) (slots : List ℕ) :
    scheduled p R l s v slots = shortRun p R l s v slots.sum := by
  induction slots with
  | nil => rfl
  | cons b bs ih =>
    have h : band m H l ≤ s+bs.sum := by omega
    rw [scheduled, first_long h, ih, List.sum_cons, Nat.add_comm b, shortRun_add]

private theorem either_stop (hl : l < m) (hn : band m H l ≤ n+1) :
    (n+1 < band m H l + m ∧ R (n+1) l = M (n+1) l) ∨
      (band m H l ≤ n ∧ R (n+1) l = p * R n l + (1-p) * R n (l+1)) := by
  by_cases he : n+1 ≤ band m H l
  · left
    refine ⟨by omega, ?_⟩
    rw [relax]
    dsimp only
    rw [ite_eq_left hl, ite_eq_left he]
  by_cases hu : n+1 < band m H l + m
  · rw [relax]
    dsimp only
    rw [ite_eq_left hl, ite_eq_right he, ite_eq_left hu]
    rcases le_total (M (n+1) l) (p * R n l + (1-p) * R n (l+1)) with hc | hc
    · exact Or.inl ⟨hu, min_eq_left hc⟩
    · exact Or.inr ⟨by omega, min_eq_right hc⟩
  exact Or.inr ⟨by omega, forced (Or.inr (by omega))⟩

/-- An optimal stop can be chosen along the hypothetical all-short path. -/
theorem chosen_stop (hl : l < m) (hn : band m H l ≤ n) :
    ∃ s, band m H l ≤ s ∧ s < band m H l + m ∧ s ≤ n ∧
      R n l = shortRun p R l s (M s l) (n-s) := by
  induction n with
  | zero =>
    unfold band at hn
    omega
  | succ n ih =>
    rcases either_stop (p := p) (M := M) (z := z) hl hn with ⟨hu, he⟩ | ⟨hb, he⟩
    · exact ⟨n+1, hn, hu, le_rfl, by rw [Nat.sub_self, shortRun, he]⟩
    obtain ⟨s, hs, hu, hsn, ev⟩ := ih hb
    refine ⟨s, hs, hu, by omega, ?_⟩
    rw [show n+1-s = (n-s)+1 by omega, shortRun, show s+(n-s) = n by omega, he, ev]

/-- Choose a single stopping count. Grouping the planned tests into arbitrary
whole slots, even empty ones, realizes the same value. -/
theorem realization (hl : l < m) (hn : band m H l ≤ n) :
    ∃ s, band m H l ≤ s ∧ s < band m H l + m ∧ s ≤ n ∧
      ∀ slots : List ℕ, slots.sum = n-s →
        R n l = scheduled p R l s (M s l) slots := by
  obtain ⟨s, hs, hu, hsn, he⟩ := chosen_stop (p := p) (M := M) (z := z) hl hn
  refine ⟨s, hs, hu, hsn, ?_⟩
  intro slots hsum
  rw [scheduled_eq hs, hsum, he]

#print axioms shortRun
#print axioms scheduled
#print axioms shortRun_add
#print axioms after_long
#print axioms first_long
#print axioms scheduled_eq
#print axioms chosen_stop
#print axioms realization

end ServiceTurnpike
