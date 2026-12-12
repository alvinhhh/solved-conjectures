import PivotDefs

namespace GLT
open Finset
abbrev SeqQ := ℤ → ℚ

def atZero (t : ℤ) : ℚ := if t = 0 then 1 else 0

def seg (a : ℕ) (f : SeqQ) (t : ℤ) : ℚ := ∑ i ∈ range a, f (t-i)

lemma seg_zero (f : SeqQ) (t : ℤ) : seg 0 f t = 0 := by simp [seg]

lemma seg_add (a c : ℕ) (f : SeqQ) (t : ℤ) :
    seg (a+c) f t = seg c f t + seg a f (t-c) := by
  unfold seg
  rw [Nat.add_comm a c, sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show t - ↑(c+i) = t-c-i by omega]

lemma seg_delta (a : ℕ) (f : SeqQ) (t : ℤ) :
    seg a f t - seg a f (t-1) = f t - f (t-a) := by
  induction a with
  | zero => simp [seg]
  | succ a ih =>
    unfold seg at *
    rw [sum_range_succ, sum_range_succ, show t-1-a=t-↑(a+1) by omega]
    linarith

lemma seg_of_delta (a : ℕ) (f : SeqQ) (t : ℤ) :
    seg a (fun s => f s - f (s-1)) t = f t - f (t-a) := by
  rw [← seg_delta]
  unfold seg
  rw [sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show t-i-1=t-1-i by omega]

lemma seg_nonneg (a : ℕ) (f : SeqQ) (h : ∀ x, 0 ≤ f x) (t : ℤ) : 0 ≤ seg a f t :=
  sum_nonneg fun _ _ => h _

lemma seg_mono (a : ℕ) (f g : SeqQ) (h : ∀ x, f x ≤ g x) (t : ℤ) :
    seg a f t ≤ seg a g t := sum_le_sum fun _ _ => h _

lemma seg_mul (a : ℕ) (c : ℚ) (f : SeqQ) (t : ℤ) :
    seg a (fun s => c * f s) t = c * seg a f t := by simp [seg, mul_sum]

lemma seg_mass (a : ℕ) (t : ℤ) :
    seg a atZero t = if 0 ≤ t ∧ t < a then 1 else 0 := by
  induction a with
  | zero => simp [seg]
  | succ a ih =>
    unfold seg at *
    rw [sum_range_succ, ih]
    unfold atZero
    split_ifs <;> first | omega | norm_num

/-- Application to f of the l-th coefficient polynomial of the list b. -/
def pol : List ℕ → ℕ → SeqQ → SeqQ
  | [], _, _, _ => 0
  | a::b, 0, f, t => seg (a+b.sum) f t
  | a::b, j+1, f, t => pol b (j+1) f t + seg a (pol b j f) t

lemma pol_cons (a : ℕ) (b : List ℕ) (j : ℕ) (f : SeqQ) (t : ℤ) :
    pol (a::b) (j+1) f t = pol b (j+1) f t + seg a (pol b j f) t := by rw [pol]

lemma pol_zero (b : List ℕ) (f : SeqQ) : pol b 0 f = seg b.sum f := by
  funext t
  cases b <;> simp [pol, seg]

lemma pol_high (b : List ℕ) (j : ℕ) (h : b.length ≤ j) (f : SeqQ) (t : ℤ) :
    pol b j f t = 0 := by
  induction b generalizing j t with
  | nil => rfl
  | cons a b ih =>
    cases j with
    | zero => simp at h
    | succ j =>
      simp at h
      rw [pol, ih (j+1) (by omega)]
      simp [seg, ih j h]

lemma pol_nonneg (b : List ℕ) (j : ℕ) (t : ℤ) : 0 ≤ pol b j atZero t := by
  induction b generalizing j t with
  | nil => simp [pol]
  | cons a b ih =>
    cases j with
    | zero => rw [pol_zero, seg_mass]; split <;> norm_num
    | succ j => rw [pol]; exact add_nonneg (ih _ _) (seg_nonneg a _ (ih _) _)

lemma pol_diff (b : List ℕ) (j : ℕ) (t : ℤ) :
    pol b (j+1) atZero (t-1) ≤ pol b (j+1) atZero t + pol b j atZero t := by
  induction b generalizing j t with
  | nil => simp [pol]
  | cons a b ih =>
    cases j with
    | zero =>
      rw [pol_cons,pol_cons,pol_zero (a::b), List.sum_cons,seg_add]
      have hz := ih 0 t
      rw [pol_zero] at hz
      rw [pol_zero]
      have hd := seg_delta a (seg b.sum atZero) t
      have hc : seg b.sum atZero t - seg b.sum atZero (t-a) =
                seg a atZero t - seg a atZero (t-b.sum) := by
        have eq := seg_add a b.sum atZero t
        rw [Nat.add_comm a b.sum,seg_add] at eq
        linarith
      have hp := seg_nonneg a atZero (by intro u; unfold atZero; split <;> norm_num) t
      linarith
    | succ j =>
      rw [pol_cons,pol_cons,pol_cons]
      have h : seg a (pol b (j+1) atZero) (t-1) ≤
          seg a (pol b (j+1) atZero) t + seg a (pol b j atZero) t := by
        unfold seg
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro i _
        rw [show t-1-i=t-i-1 by omega]
        exact ih j _
      linarith [ih (j+1) t]

lemma seg_slide (a : ℕ) (f g : SeqQ) (hg : ∀ t, 0 ≤ g t)
    (h : ∀ t, f (t-1) ≤ f t + g t) (t : ℤ) :
    seg a f t ≤ a * f t + a * seg a g t := by
  have hstep : ∀ i : ℕ, f (t-i) ≤ f t + seg i g t := by
    intro i
    induction i with
    | zero => simp [seg]
    | succ i ih =>
      rw [show t-↑(i+1)=t-i-1 by omega]
      unfold seg at *
      rw [sum_range_succ]
      linarith [h (t-i)]
  calc
    _ ≤ ∑ _i ∈ range a, (f t + seg a g t) := by
      apply sum_le_sum
      intro i hi
      refine (hstep i).trans (add_le_add le_rfl ?_)
      exact sum_le_sum_of_subset_of_nonneg (range_mono (le_of_lt (mem_range.mp hi))) (fun _ _ _ => hg _)
    _ = _ := by simp

theorem pol_ratio (b : List ℕ) (j : ℕ) (t : ℤ) :
    (j+1:ℚ) * pol b (j+1) atZero t ≤ b.sum * pol b j atZero t := by
  induction b generalizing j t with
  | nil => simp [pol]
  | cons a b ih =>
    cases j with
    | zero =>
      rw [pol_cons,pol_zero (a::b),pol_zero b,List.sum_cons]
      have h := ih 0 t
      rw [pol_zero,seg_mass] at h
      rw [seg_mass]
      simp only [Nat.cast_add, Nat.cast_zero, Nat.zero_add] at h ⊢
      by_cases ht : 0 ≤ t ∧ t < ↑(a+b.sum)
      · simp only [Nat.cast_add] at ht
        rw [ite_eq_left ht]
        have hs : seg a (seg b.sum atZero) t ≤ a := by
          calc
            _ ≤ ∑ _i ∈ range a, (1:ℚ) := by
              apply sum_le_sum
              intro i _
              rw [seg_mass]
              split <;> norm_num
            _ = _ := by simp
        split_ifs at h <;> linarith [show (0:ℚ) ≤ b.sum by positivity]
      · simp only [Nat.cast_add] at ht
        rw [ite_eq_right ht]
        rw [ite_eq_right (by omega : ¬ (0 ≤ t ∧ t < ↑b.sum))] at h
        have hs : seg a (seg b.sum atZero) t = 0 := by
          apply sum_eq_zero
          intro i hi
          have := mem_range.mp hi
          rw [seg_mass,ite_eq_right (by omega)]
        linarith
    | succ j =>
      rw [pol_cons,pol_cons, List.sum_cons]
      simp only [Nat.cast_add, Nat.cast_one]
      have hs := seg_slide a (pol b (j+1) atZero) (pol b j atZero)
        (pol_nonneg b j) (pol_diff b j) t
      have h : (j+1:ℚ)*seg a (pol b (j+1) atZero) t ≤ b.sum * seg a (pol b j atZero) t := by
        rw [← seg_mul,← seg_mul]
        exact seg_mono a _ _ (ih j) t
      have hi := ih (j+1) t
      simp only [Nat.cast_add, Nat.cast_one] at hi
      linarith

end GLT
