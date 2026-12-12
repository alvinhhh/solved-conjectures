import PivotDefinition

namespace GLT
open Finset

/-- Sum of the Shapley–Shubik indices of the labelled marked voters.
A predecessor coalition for mark `i` consists of other marks `S` and `k`
of the `m` units. The factorials order the two sides of the pivot. -/
def markedShapley (b : List ℕ) (m : ℕ) (T : ℤ) : ℚ :=
  ∑ i : Fin b.length, ∑ S ∈ (univ.erase i).powerset, ∑ k ∈ range (m+1),
    if (∑ x ∈ S, b.get x : ℕ) + (k:ℤ) < T ∧
        T ≤ (∑ x ∈ S, b.get x : ℕ) + (k:ℤ) + b.get i then
      (m.choose k : ℚ) * (k+S.card).factorial *
        (m-k+(b.length-1-S.card)).factorial / (m+b.length).factorial
    else 0

private theorem all_weight (b : List ℕ) : ∑ i, b.get i = b.sum := by
  induction b with
  | nil => simp
  | cons a b ih =>
    let g : Fin (b.length+1) → ℕ := (a :: b).get
    change ∑ i, g i = a + b.sum
    rw [Fin.univ_succ, sum_cons, sum_map, ← ih]
    rfl

/-- Count each arriving mark inside the coalition and each departing
choice of the next mark outside the coalition. -/
private theorem mark_count {n : ℕ} (F G : Finset (Fin n) → ℚ) :
    (∑ i : Fin n, ∑ S ∈ (univ.erase i).powerset, (F (insert i S) - G S)) =
      ∑ S ∈ (univ : Finset (Fin n)).powerset,
        ((S.card : ℚ) * F S - ((n-S.card : ℕ) : ℚ) * G S) := by
  let H (i : Fin n) (S : Finset (Fin n)) :=
    (if i ∈ S then F S else 0) - (if i ∉ S then G S else 0)
  trans ∑ i : Fin n, ∑ S ∈ univ.powerset, H i S
  · apply sum_congr rfl
    intro i _
    have hh : (univ : Finset (Fin n)) = insert i (univ.erase i) :=
      (insert_erase (mem_univ i)).symm
    conv => rhs; rw [hh, sum_powerset_insert (notMem_erase i univ), ← sum_add_distrib]
    apply sum_congr rfl
    intro S hS
    have hi : i ∉ S := fun h => notMem_erase i univ (mem_powerset.mp hS h)
    simp [H, hi, sub_eq_add_neg, add_comm]
  · rw [sum_comm]
    apply sum_congr rfl
    intro S _
    simp only [H, sum_sub_distrib, sum_ite_mem, univ_inter, ← sum_filter,
      filter_notMem_eq_sdiff, sum_const, nsmul_eq_mul,
      card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]

private def edge (N p : ℕ) : ℚ :=
  (p.factorial : ℚ) * (N-(p+1)).factorial / N.factorial

private def win (T : ℤ) (w k : ℕ) : ℚ := if T ≤ (w:ℤ) + k then 1 else 0

private def arrive (n m : ℕ) (T : ℤ) (s w k : ℕ) : ℚ :=
  (m.choose k : ℚ) * edge (m+n) (k+s-1) * win T w k

private def depart (n m : ℕ) (T : ℤ) (s w k : ℕ) : ℚ :=
  (m.choose k : ℚ) * edge (m+n) (k+s) * win T w k

private theorem transition (T x d : ℤ) (hd : 0 ≤ d) (a : ℚ) :
    (if x < T ∧ T ≤ x+d then a else 0) =
      a * (if T ≤ x+d then 1 else 0) - a * (if T ≤ x then 1 else 0) := by
  by_cases hx : T ≤ x
  · simp [hx, show T ≤ x+d by omega, not_lt.mpr hx]
  · simp [hx, lt_of_not_ge hx]

private theorem choose_out (m k : ℕ) (hk : k < m) :
    ((m-k : ℕ) : ℚ) * (m.choose k : ℚ) = (m:ℚ) * (m-1).choose k := by
  cases m with
  | zero => omega
  | succ l =>
    rw [Nat.succ_sub_one, mul_comm, mul_comm (↑(l+1) : ℚ)]
    exact_mod_cast (Nat.choose_mul_succ_eq l k).symm

private theorem choose_in (m k : ℕ) (hk : k < m) :
    ((k+1 : ℕ) : ℚ) * (m.choose (k+1) : ℚ) = (m:ℚ) * (m-1).choose k := by
  rw [← choose_out m k hk, mul_comm, mul_comm (↑(m-k) : ℚ)]
  exact_mod_cast Nat.choose_succ_right_eq m k

private theorem mark_flow (b : List ℕ) (m : ℕ) (T : ℤ) :
    markedShapley b m T =
      ∑ S ∈ (univ : Finset (Fin b.length)).powerset, ∑ k ∈ range (m+1),
        ((S.card : ℚ) * arrive b.length m T S.card (∑ x ∈ S, b.get x) k -
        ((b.length-S.card : ℕ) : ℚ) * depart b.length m T S.card (∑ x ∈ S, b.get x) k) := by
  let F (S : Finset (Fin b.length)) :=
    ∑ k ∈ range (m+1), arrive b.length m T S.card (∑ x ∈ S, b.get x) k
  let G (S : Finset (Fin b.length)) :=
    ∑ k ∈ range (m+1), depart b.length m T S.card (∑ x ∈ S, b.get x) k
  trans ∑ i : Fin b.length, ∑ S ∈ (univ.erase i).powerset, (F (insert i S) - G S)
  · unfold markedShapley
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro S hS
    have hi : i ∉ S := fun h => notMem_erase i univ (mem_powerset.mp hS h)
    simp only [F, G, ← sum_sub_distrib, card_insert_of_notMem hi, sum_insert hi]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    have hs : S.card + 1 ≤ b.length := by
      simpa [card_insert_of_notMem hi] using (insert i S).card_le_univ
    rw [transition _ _ _ (by omega)]
    simp only [arrive, depart, win, edge, Nat.cast_add,
      show k+(S.card+1)-1 = k+S.card by omega,
      show m+b.length-(k+S.card+1) = m-k+(b.length-1-S.card) by omega,
      show (b.get i:ℤ)+(∑ x ∈ S, b.get x : ℕ)+k =
        (∑ x ∈ S, b.get x : ℕ)+(k:ℤ)+b.get i by omega]
    ring
  · rw [mark_count]
    simp only [F, G, mul_sum, sum_sub_distrib]

private theorem unit_flow (n m s w : ℕ) (T : ℤ) (hs : s ≤ n) :
    (∑ k ∈ range m, if w + (k:ℤ) + 1 = T then
      (m:ℚ) * (m-1).choose k * (k+s).factorial *
        (m-1-k+(n-s)).factorial / (m+n).factorial else 0) =
    ∑ k ∈ range (m+1), ((k:ℚ) * arrive n m T s w k -
      ((m-k : ℕ) : ℚ) * depart n m T s w k) := by
  rw [sum_sub_distrib, sum_range_succ', sum_range_succ (fun k =>
    ((m-k : ℕ) : ℚ) * depart n m T s w k)]
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.sub_self, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  have h := mem_range.mp hk
  simp only [show (w + (k:ℤ) + 1 = T) = (w+(k:ℤ) < T ∧ T ≤ w+(k:ℤ)+1) by
    apply propext; omega]
  rw [transition _ _ _ (by omega)]
  simp only [arrive, depart, win, edge,
    show k+1+s-1 = k+s by omega,
    show m+n-(k+s+1) = m-1-k+(n-s) by omega]
  rw [← mul_assoc (↑(k+1) : ℚ), ← mul_assoc (↑(k+1) : ℚ), choose_in m k h,
    ← mul_assoc (↑(m-k) : ℚ), ← mul_assoc (↑(m-k) : ℚ), choose_out m k h,
    Nat.cast_add, Nat.cast_one, ← add_assoc (w:ℤ)]
  ring

private theorem factorial_step (p : ℕ) (h : 0 < p) :
    (p:ℚ) * (p-1).factorial = p.factorial := by
  cases p with
  | zero => omega
  | succ r => exact_mod_cast (Nat.factorial_succ r).symm

private theorem edge_balance (N p : ℕ) (hp : 0 < p) (hle : p ≤ N) :
    (p:ℚ) * edge N (p-1) - ((N-p : ℕ) : ℚ) * edge N p =
      if p = N then 1 else 0 := by
  rw [edge, Nat.sub_add_cancel hp, ← mul_div_assoc, ← mul_assoc, factorial_step p hp]
  by_cases h : p = N
  · subst p
    have hfac : (N.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
    simp [hfac]
  · rw [ite_eq_right h, edge, ← mul_div_assoc (↑(N-p) : ℚ),
      mul_left_comm (↑(N-p) : ℚ), show N-(p+1) = N-p-1 by omega,
      factorial_step (N-p) (by omega), sub_self]

private theorem balance (n m s w k : ℕ) (T : ℤ) (hs : s ≤ n) (hk : k ≤ m)
    (hzero : k+s = 0 → w+(k:ℤ) < T)
    (hfull : k+s = m+n → T ≤ w+(k:ℤ)) :
    ((s:ℚ) * arrive n m T s w k - ((n-s : ℕ) : ℚ) * depart n m T s w k) +
    ((k:ℚ) * arrive n m T s w k - ((m-k : ℕ) : ℚ) * depart n m T s w k) =
      if s = n ∧ k = m then 1 else 0 := by
  by_cases hz : k+s = 0
  · have hne : ¬ (s = n ∧ k = m) := by
      rintro ⟨rfl, rfl⟩
      exact (not_le.mpr (hzero hz)) (hfull rfl)
    simp [arrive, depart, win, not_le.mpr (hzero hz), hne]
  trans ((m.choose k : ℚ) * win T w k) *
    (((k+s:ℕ):ℚ) * edge (m+n) (k+s-1) - ((m+n-(k+s):ℕ):ℚ) * edge (m+n) (k+s))
  · simp only [arrive, depart, Nat.cast_sub hs, Nat.cast_sub hk,
      Nat.cast_sub (by omega : k+s ≤ m+n), Nat.cast_add]
    ring
  rw [edge_balance _ _ (by omega) (by omega)]
  by_cases h : k+s = m+n
  · have hk' : k = m := by omega
    have hs' : s = n := by omega
    rw [ite_eq_left h, ite_eq_left ⟨hs', hk'⟩, win, ite_eq_left (hfull h), hk']
    simp
  · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero]

/-- Each nonempty intermediate coalition has equal total incoming and
outgoing order counts. The empty coalition loses and the full one wins. -/
theorem marked_eq_complement (b : List ℕ) (m : ℕ) (T : ℤ)
    (hT : 0 < T) (hu : T ≤ (m:ℤ) + b.sum) :
    markedShapley b m T = 1 - shapley b m T := by
  rw [eq_sub_iff_add_eq, mark_flow, shapley, ← sum_add_distrib]
  trans ∑ S ∈ (univ : Finset (Fin b.length)).powerset,
    ∑ k ∈ range (m+1), if S = univ ∧ k = m then (1:ℚ) else 0
  · apply sum_congr rfl
    intro S _
    have hs : S.card ≤ b.length := by simpa using S.card_le_univ
    have hS : S.card = b.length ↔ S = univ := by simpa using card_eq_iff_eq_univ S
    rw [unit_flow _ _ _ _ _ hs, ← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    simp only [← hS]
    apply balance _ _ _ _ _ _ hs (by omega)
    · intro h
      have hempty : S = ∅ := card_eq_zero.mp (by omega)
      rw [hempty, sum_empty]
      omega
    · intro h
      have hall : S = univ := hS.mp (by omega)
      rw [hall, all_weight]
      omega
  · rw [sum_eq_single_of_mem univ (mem_powerset.mpr (subset_refl _))]
    · simp
    · intro S _ hne
      simp [hne]

end GLT

#print axioms GLT.marked_eq_complement
