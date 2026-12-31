import Init

namespace WordProfile

/-- Positive Smith orders and restricted kernel degrees, with multiplicity.
Zero degrees are retained. -/
structure Profile where
  orders : List Nat
  degrees : List Nat
  positive : ∀ e ∈ orders, 0 < e

def capped (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => min k x + capped k xs

def excess (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (k - x) + excess k xs

def tailCount (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if k < x then 1 else 0) + tailCount k xs

def largest : List Nat → Nat
  | [] => 0
  | x :: xs => max x (largest xs)

/-- Predicted half of the difference between the slot count and the rank. -/
def deficit (p : Profile) (k : Nat) : Nat :=
  capped k p.orders + capped k p.degrees

def loops (p : Profile) (k : Nat) : Nat :=
  excess k p.degrees

def freeLoops (p : Profile) (a k : Nat) : Nat :=
  k * a + loops p k

def index (p : Profile) : Nat :=
  max 1 (max (largest p.orders) (largest p.degrees))

theorem split_sum (k : Nat) (xs : List Nat) :
    capped k xs + excess k xs = k * xs.length := by
  induction xs with
  | nil => exact (Nat.mul_zero k).symm
  | cons x xs ih =>
    rw [capped, excess, List.length_cons, Nat.mul_succ]
    by_cases h : k ≤ x
    · rw [Nat.min_eq_left h]
      omega
    · rw [Nat.min_eq_right (show x ≤ k by omega)]
      omega

/-- The free-bottom and zero-bottom counts determine the observed deficit. -/
theorem deficit_of_counts (p : Profile) (k c d : Nat)
    (hfree : c + d = k * p.degrees.length + capped k p.orders)
    (hzero : c = loops p k) : d = deficit p k := by
  unfold loops at hzero
  unfold deficit
  have hs := split_sum k p.degrees
  omega

theorem capped_step (k : Nat) (xs : List Nat) :
    capped (k + 1) xs = capped k xs + tailCount k xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [capped, tailCount, ih]
    by_cases h : k < x
    · rw [ite_eq_left h, Nat.min_eq_left (show k + 1 ≤ x by omega),
        Nat.min_eq_left (show k ≤ x by omega)]
      omega
    · rw [ite_eq_right h, Nat.min_eq_right (show x ≤ k + 1 by omega),
        Nat.min_eq_right (show x ≤ k by omega)]
      omega

theorem excess_step (k : Nat) (xs : List Nat) :
    excess (k + 1) xs + tailCount k xs = excess k xs + xs.length := by
  have h := split_sum (k + 1) xs
  rw [capped_step, Nat.add_mul, Nat.one_mul] at h
  have hs := split_sum k xs
  omega

theorem deficit_step (p : Profile) (k : Nat) :
    deficit p (k + 1) = deficit p k +
      (tailCount k p.orders + tailCount k p.degrees) := by
  unfold deficit
  rw [capped_step, capped_step]
  omega

theorem deficit_diff (p : Profile) (k : Nat) :
    deficit p (k + 1) - deficit p k =
      tailCount k p.orders + tailCount k p.degrees := by
  rw [deficit_step]
  omega

theorem loops_diff (p : Profile) (k : Nat) :
    loops p (k + 1) - loops p k = p.degrees.length - tailCount k p.degrees := by
  unfold loops
  have h := excess_step k p.degrees
  omega

theorem freeLoops_step (p : Profile) (a k : Nat) :
    freeLoops p a (k + 1) + tailCount k p.degrees =
      freeLoops p a k + (a + p.degrees.length) := by
  unfold freeLoops loops
  rw [Nat.add_mul, Nat.one_mul]
  have h := excess_step k p.degrees
  omega

theorem freeLoops_diff (p : Profile) (a k : Nat) :
    freeLoops p a (k + 1) - freeLoops p a k =
      (a + p.degrees.length) - tailCount k p.degrees := by
  have h := freeLoops_step p a k
  omega

/-- The two rank identities include the parity and range hypotheses. -/
theorem half_rank_drop (p : Profile) (k n r s : Nat)
    (hr : n = r + 2 * deficit p k)
    (hs : n = s + 2 * deficit p (k + 1)) :
    (r - s) / 2 = tailCount k p.orders + tailCount k p.degrees := by
  rw [deficit_step] at hs
  omega

theorem tail_zero_iff (k : Nat) (xs : List Nat) :
    tailCount k xs = 0 ↔ ∀ x ∈ xs, x ≤ k := by
  induction xs with
  | nil => simp [tailCount]
  | cons x xs ih =>
    rw [tailCount, List.forall_mem_cons, ← ih]
    by_cases h : k < x
    · rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
      omega

private theorem max_bound (u v k : Nat) :
    max u v ≤ k ↔ u ≤ k ∧ v ≤ k := by
  by_cases h : u ≤ v
  · rw [Nat.max_eq_right h]
    omega
  · rw [Nat.max_eq_left (show v ≤ u by omega)]
    omega

theorem largest_le_iff (k : Nat) (xs : List Nat) :
    largest xs ≤ k ↔ ∀ x ∈ xs, x ≤ k := by
  induction xs with
  | nil => simp [largest]
  | cons x xs ih =>
    rw [largest, max_bound, ih, List.forall_mem_cons]

theorem deficit_stable_iff (p : Profile) (k : Nat) :
    deficit p (k + 1) = deficit p k ↔
      (∀ e ∈ p.orders, e ≤ k) ∧ (∀ d ∈ p.degrees, d ≤ k) := by
  rw [deficit_step, ← tail_zero_iff k p.orders, ← tail_zero_iff k p.degrees]
  omega

theorem index_le_iff (p : Profile) (k : Nat) :
    index p ≤ k ↔ 1 ≤ k ∧ deficit p (k + 1) = deficit p k := by
  simp only [index, max_bound, largest_le_iff, deficit_stable_iff]

theorem first_stabilization (p : Profile) :
    1 ≤ index p ∧ deficit p (index p + 1) = deficit p (index p) ∧
      ∀ k, 1 ≤ k → deficit p (k + 1) = deficit p k → index p ≤ k := by
  have h := (index_le_iff p (index p)).mp (Nat.le_refl _)
  exact ⟨h.1, h.2, fun k hk he => (index_le_iff p k).mpr ⟨hk, he⟩⟩

theorem deficit_plateau (p : Profile) (j : Nat) :
    deficit p (index p + j) = deficit p (index p) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := (index_le_iff p (index p + j)).mp (by omega)
    exact h.2.trans ih

theorem deficit_two_eq_one_iff (p : Profile) :
    deficit p 2 = deficit p 1 ↔
      (∀ e ∈ p.orders, e ≤ 1) ∧ (∀ d ∈ p.degrees, d ≤ 1) :=
  deficit_stable_iff p 1

theorem freeLoops_two_eq_one_iff (p : Profile) (a : Nat)
    (hd : ∀ d ∈ p.degrees, d ≤ 1) :
    freeLoops p a 2 = freeLoops p a 1 ↔ a = 0 ∧ p.degrees = [] := by
  have ht := (tail_zero_iff 1 p.degrees).mpr hd
  have hs := freeLoops_step p a 1
  have hempty : p.degrees.length = 0 ↔ p.degrees = [] := by
    cases p.degrees <;> simp
  rw [ht, Nat.add_zero] at hs
  change freeLoops p a 2 = freeLoops p a 1 + (a + p.degrees.length) at hs
  rw [← hempty]
  omega

theorem both_two_eq_one_iff (p : Profile) (a : Nat) :
    deficit p 2 = deficit p 1 ∧ freeLoops p a 2 = freeLoops p a 1 ↔
      (∀ e ∈ p.orders, e ≤ 1) ∧ a = 0 ∧ p.degrees = [] := by
  constructor
  · intro h
    have hb := (deficit_two_eq_one_iff p).mp h.1
    exact ⟨hb.1, (freeLoops_two_eq_one_iff p a hb.2).mp h.2⟩
  · intro h
    have hd : ∀ d ∈ p.degrees, d ≤ 1 := by simp [h.2.2]
    exact ⟨(deficit_two_eq_one_iff p).mpr ⟨h.1, hd⟩,
      (freeLoops_two_eq_one_iff p a hd).mpr h.2⟩

end WordProfile
