import AnchorShift

/-!
# Anchor shift, full count (supplement to `AnchorShift`)

`AnchorShift.anchors_changed` compares only the right anchors `n * m` and gets `q / n` changed
anchors.  Here every left anchor is paired with a right anchor in its residue class, for
`q = n * k`, which gives `q` changed anchors.

* `cyc q d`: the cyclic shift by `d` on the indices `[0, q)`.  Left anchor `m` is paired with
  right anchor `cyc q d m`, where `d < n` is chosen with `n ∣ q + c + d`.  So the old position
  `q + c + cyc q d m` of the right anchor is `m` plus a multiple of `n` (two copies of the
  index range, a fixed shift apart, wrapped around using `n ∣ q`).
* `anchors_changed_full`: with `q = n * k` and `n ∤ s`, at least `q` anchors change owner.
* `anchor_shift_full`, `anchor_shift_one_full`, `anchor_shift_observed_full`: the endpoints of
  `AnchorShift` with `k` replaced by `n * k`.
* `anchors_changed_same_eq`: if the word does not change at all (`P = Q`), exactly `q` anchors
  change owner, so the constant `q` cannot be improved in these statements.

Nothing in `AnchorShift` is modified.  The statements are about one interval and two fixed
words (or two groups of `n` observations); they say nothing about the first case of the stage
argument, in which at least one outside run has no constant group of observations.
-/

namespace AnchorShift

variable {n : ℕ}

/-- The cyclic shift by `d` on the indices `[0, q)` (used with `d ≤ q`). -/
def cyc (q d m : ℕ) : ℕ := if m + d < q then m + d else m + d - q

theorem cyc_lt {q d m : ℕ} (hd : d ≤ q) (hm : m < q) : cyc q d m < q := by
  unfold cyc
  by_cases h : m + d < q
  · rw [ite_eq_left h]
    exact h
  · rw [ite_eq_right h]
    omega

theorem cyc_inj {q d i j : ℕ} (hi : i < q) (hj : j < q) (h : cyc q d i = cyc q d j) :
    i = j := by
  unfold cyc at h
  by_cases h1 : i + d < q
  · by_cases h2 : j + d < q
    · rw [ite_eq_left h1, ite_eq_left h2] at h
      omega
    · rw [ite_eq_left h1, ite_eq_right h2] at h
      omega
  · by_cases h2 : j + d < q
    · rw [ite_eq_right h1, ite_eq_left h2] at h
      omega
    · rw [ite_eq_right h1, ite_eq_right h2] at h
      omega

/-- The old position of right anchor `cyc (n * k) d m` is congruent to `m` modulo `n`. -/
theorem cyc_mod {k c d e m : ℕ} (hde : n * k + c + d = n * e) :
    (n * k + c + cyc (n * k) d m) % n = m % n := by
  unfold cyc
  by_cases h : m + d < n * k
  · rw [ite_eq_left h]
    have e1 : n * k + c + (m + d) = m + n * e := by omega
    rw [e1]
    exact Nat.add_mul_mod_self_left m n e
  · rw [ite_eq_right h]
    have e2 : n * k + c + (m + d - n * k) + n * k = m + n * e := by omega
    have e3 := Nat.add_mul_mod_self_left (n * k + c + (m + d - n * k)) n k
    rw [e2] at e3
    exact e3.symm.trans (Nat.add_mul_mod_self_left m n e)

/-- If `τ` is injective on `[0, N)` and for every `m < N` either `m ∈ A` or `τ m ∈ B`, then
`N ≤ |A| + |B|`. -/
theorem card_cover_on {N : ℕ} {A B : Finset ℕ} {τ : ℕ → ℕ}
    (hτ : ∀ i j, i < N → j < N → τ i = τ j → i = j)
    (h : ∀ m, m < N → m ∈ A ∨ τ m ∈ B) : N ≤ A.card + B.card := by
  have hcover : Finset.range N ⊆
      A ∪ Finset.filter (fun m => τ m ∈ B) (Finset.range N) := by
    intro m hm
    rcases h m (Finset.mem_range.1 hm) with h' | h'
    · exact Finset.mem_union_left _ h'
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hm, h'⟩)
  have h1 := Finset.card_le_card hcover
  have h2 := Finset.card_union_le A (Finset.filter (fun m => τ m ∈ B) (Finset.range N))
  have h3 : (Finset.filter (fun m => τ m ∈ B) (Finset.range N)).card ≤ B.card := by
    refine Finset.card_le_card_of_injOn τ ?_ ?_
    · intro m hm
      exact Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hm)).2
    · intro i hi j hj hij
      exact hτ i j (Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).1)
        (Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1) hij
  rw [Finset.card_range] at h1
  omega

/-- **Anchor shift, full count.**  With `n * k` left anchors, `c` middle goods, `n * k` right
anchors before, and `s` further middle goods after (`n ∤ s`), both words locally distinct:
at least `n * k` anchors change owner. -/
theorem anchors_changed_full (hn : 2 ≤ n) {P Q : ℕ → Fin n} {k c s : ℕ} (hs : ¬ n ∣ s)
    (hP : LocallyDistinct P (2 * (n * k) + c))
    (hQ : LocallyDistinct Q (2 * (n * k) + c + s)) :
    n * k ≤ (leftChanged P Q (n * k)).card + (rightChanged P Q (n * k) c s).card := by
  have hn0 : 0 < n := by omega
  have hPper := periodic_of_locallyDistinct hP
  obtain ⟨d, hd, e, he⟩ := exists_phase hn0 (n * k + c)
  by_cases hk : k = 0
  · have h0 : n * k = 0 := by rw [hk, Nat.mul_zero]
    omega
  · have hk1 : 1 ≤ k := by omega
    have hq1 := Nat.mul_le_mul_left n hk1
    have hq : n ≤ n * k := by omega
    refine card_cover_on (τ := cyc (n * k) d) ?_ ?_
    · intro i j hi hj h
      exact cyc_inj hi hj h
    · intro m hm
      have ht : cyc (n * k) d m < n * k := cyc_lt (by omega) hm
      rcases pair_changed hn0 hPper hQ hq hs hm ht (cyc_mod he) with h | h
      · exact Or.inl (mem_leftChanged.2 ⟨hm, h⟩)
      · exact Or.inr (mem_rightChanged.2 ⟨ht, h⟩)

/-! ## Endpoints -/

/-- `anchor_shift` with `n * k` in place of `k`. -/
theorem anchor_shift_full (hn : 2 ≤ n) {P Q : ℕ → Fin n} {k c s a b : ℕ} (hs : ¬ n ∣ s)
    (hP : AlignedFull P (2 * (n * k) + c) a) (hQ : AlignedFull Q (2 * (n * k) + c + s) b) :
    n * k ≤ (leftChanged P Q (n * k)).card + (rightChanged P Q (n * k) c s).card := by
  have hn0 : 0 < n := by omega
  exact anchors_changed_full hn hs (locallyDistinct_of_alignedFull hn0 hP)
    (locallyDistinct_of_alignedFull hn0 hQ)

/-- `anchor_shift_one` with `n * k` in place of `k`: exactly one extra middle good. -/
theorem anchor_shift_one_full (hn : 2 ≤ n) {P Q : ℕ → Fin n} {k c a b : ℕ}
    (hP : AlignedFull P (2 * (n * k) + c) a) (hQ : AlignedFull Q (2 * (n * k) + c + 1) b) :
    n * k ≤ (leftChanged P Q (n * k)).card + (rightChanged P Q (n * k) c 1).card :=
  anchor_shift_full hn (fun h => by have h' := Nat.le_of_dvd (by omega) h; omega) hP hQ

/-- `anchor_shift_observed` with `n * k` in place of `k`, under the same hypotheses: `g` is
the group of `n` observations before the middle insertion and `g'` the group after it. -/
theorem anchor_shift_observed_full (hn : 2 ≤ n) {g g' : ℕ → ℕ → Fin n} {k c a b : ℕ}
    (hg : Observed g a (2 * (n * k) + c)) (hg' : Observed g' b (2 * (n * k) + c + 1)) :
    n * k ≤ (leftChanged (fun j => g 0 (a + j)) (fun j => g' 0 (b + j)) (n * k)).card +
      (rightChanged (fun j => g 0 (a + j)) (fun j => g' 0 (b + j)) (n * k) c 1).card :=
  anchor_shift_one_full hn (alignedFull_of_observed hg) (alignedFull_of_observed hg')

/-! ## Checks: the count `n * k` is attained -/

/-- If the word is the same before and after, at most `q` anchors change (the left ones do
not). -/
theorem anchors_changed_same_le (Q : ℕ → Fin n) (q c s : ℕ) :
    (leftChanged Q Q q).card + (rightChanged Q Q q c s).card ≤ q := by
  have h1 : leftChanged Q Q q = ∅ := by
    unfold leftChanged
    exact Finset.filter_false_of_mem (fun _ _ h => h rfl)
  have h2 : (rightChanged Q Q q c s).card ≤ (Finset.range q).card := by
    unfold rightChanged
    exact Finset.card_filter_le _ _
  rw [Finset.card_range] at h2
  rw [h1, Finset.card_empty]
  omega

/-- For an unchanged locally distinct word the number of changed anchors is exactly `n * k`. -/
theorem anchors_changed_same_eq (hn : 2 ≤ n) {Q : ℕ → Fin n} {k c s : ℕ} (hs : ¬ n ∣ s)
    (hQ : LocallyDistinct Q (2 * (n * k) + c + s)) :
    (leftChanged Q Q (n * k)).card + (rightChanged Q Q (n * k) c s).card = n * k := by
  have hP : LocallyDistinct Q (2 * (n * k) + c) := fun j hj => hQ j (by omega)
  have h1 := anchors_changed_full hn hs hP hQ
  have h2 := anchors_changed_same_le Q (n * k) c s
  omega

/-- `anchor_shift_one_full` applies non-vacuously (`n = 2`, `k = 1`, `c = 0`). -/
example : 2 * 1 ≤ (leftChanged alt alt (2 * 1)).card + (rightChanged alt alt (2 * 1) 0 1).card :=
  anchor_shift_one_full (Nat.le_refl 2)
    (alignedFull_of_locallyDistinct 0 (alt_locallyDistinct _))
    (alignedFull_of_locallyDistinct 0 (alt_locallyDistinct _))

/-- In that instance exactly `2 = n * k` anchors change. -/
example : (leftChanged alt alt 2).card + (rightChanged alt alt 2 0 1).card = 2 := by decide

end AnchorShift

#print axioms AnchorShift.cyc
#print axioms AnchorShift.cyc_lt
#print axioms AnchorShift.cyc_inj
#print axioms AnchorShift.cyc_mod
#print axioms AnchorShift.card_cover_on
#print axioms AnchorShift.anchors_changed_full
#print axioms AnchorShift.anchor_shift_full
#print axioms AnchorShift.anchor_shift_one_full
#print axioms AnchorShift.anchor_shift_observed_full
#print axioms AnchorShift.anchors_changed_same_le
#print axioms AnchorShift.anchors_changed_same_eq
