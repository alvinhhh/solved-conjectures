import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Anchor shift obstruction (AFTD OP-4470, good case of the cost per stage)

Positions inside one interval are indexed from `0`; owners are `Fin n`.

* `AlignedFull w len a`: the fixed word `w` on `[0, len)` is seen at `n` successive phases
  `k < n` (left endpoint at global rank `a + k`), and every length-`n` window that is a
  global round at one of these phases has distinct owners.
* `locallyDistinct_of_alignedFull`: this is local distinctness of all length-`n` windows.
* `periodic_of_alignedFull`: hence `w (j + n) = w j` on the interval.
* `anchors_changed`: with `q` left anchors, `c` old middle goods, `q` right anchors, and `s`
  extra middle goods afterwards (`n ∤ s`), at least `q / n` anchors change owner.  Left anchor
  `i` sits at position `i` before and after; right anchor `i` moves from `q + c + i` to
  `q + c + s + i`.  Only right anchors `n * m` and the left anchors in their residue class,
  `(q + c) % n + n * m`, are compared.
* `anchor_shift`, `anchor_shift_one`, `anchor_shift_observed`: endpoints for `q = n * k`.
-/

namespace AnchorShift

variable {n : ℕ}

/-- The owners at positions `j, …, j + n - 1` are pairwise distinct. -/
def WindowDistinct (w : ℕ → Fin n) (j : ℕ) : Prop :=
  ∀ x y, j ≤ x → x < j + n → j ≤ y → y < j + n → w x = w y → x = y

/-- Every length-`n` window contained in `[0, len)` has distinct owners. -/
def LocallyDistinct (w : ℕ → Fin n) (len : ℕ) : Prop :=
  ∀ j, j + n ≤ len → WindowDistinct w j

/-- Full aligned rank windows at the `n` successive starting phases `a, …, a + n - 1`. -/
def AlignedFull (w : ℕ → Fin n) (len a : ℕ) : Prop :=
  ∀ k, k < n → ∀ j, j + n ≤ len → n ∣ a + k + j → WindowDistinct w j

/-- `n` successive observations `g 0, …, g (n - 1)` of allocations by global rank (from `0`).
At observation `k` the interval occupies ranks `[a + k, a + k + len)`.  Every global round
`[n * m, n * m + n)` inside it has distinct owners, and its word of owners never changes. -/
def Observed (g : ℕ → ℕ → Fin n) (a len : ℕ) : Prop :=
  (∀ k, k < n → ∀ m, a + k ≤ n * m → n * m + n ≤ a + k + len →
      WindowDistinct (g k) (n * m)) ∧
    ∀ k, k < n → ∀ j, j < len → g k (a + k + j) = g 0 (a + j)

/-! ## Aligned phases give local distinctness -/

theorem exists_phase (hn : 0 < n) (x : ℕ) : ∃ k, k < n ∧ n ∣ x + k := by
  have h1 : (n - 1 + 1) * x = (n - 1) * x + x := Nat.add_one_mul (n - 1) x
  have h2 : n - 1 + 1 = n := by omega
  rw [h2] at h1
  refine ⟨(n - 1) * x % n, Nat.mod_lt _ hn, Nat.dvd_of_mod_eq_zero ?_⟩
  rw [Nat.add_mod_mod, show x + (n - 1) * x = n * x by omega]
  exact Nat.mul_mod_right n x

theorem locallyDistinct_of_alignedFull (hn : 0 < n) {w : ℕ → Fin n} {len a : ℕ}
    (h : AlignedFull w len a) : LocallyDistinct w len := by
  intro j hj
  obtain ⟨k, hk, hdvd⟩ := exists_phase hn (a + j)
  have e : a + k + j = a + j + k := by omega
  exact h k hk j hj (by rw [e]; exact hdvd)

theorem alignedFull_of_locallyDistinct {w : ℕ → Fin n} {len : ℕ} (a : ℕ)
    (h : LocallyDistinct w len) : AlignedFull w len a :=
  fun _ _ j hj _ => h j hj

theorem alignedFull_of_observed {g : ℕ → ℕ → Fin n} {a len : ℕ} (hg : Observed g a len) :
    AlignedFull (fun j => g 0 (a + j)) len a := by
  intro k hk j hj hdvd x y hx1 hx2 hy1 hy2 hxy
  obtain ⟨m, hm⟩ := hdvd
  have hxy' : g 0 (a + x) = g 0 (a + y) := hxy
  rw [← hg.2 k hk x (by omega), ← hg.2 k hk y (by omega)] at hxy'
  have h := hg.1 k hk m (by omega) (by omega) (a + k + x) (a + k + y)
    (by omega) (by omega) (by omega) (by omega) hxy'
  omega

/-! ## Local distinctness gives period `n` -/

theorem periodic_of_locallyDistinct {w : ℕ → Fin n} {len : ℕ} (hd : LocallyDistinct w len) :
    ∀ j, j + n < len → w (j + n) = w j := by
  intro j hj
  by_cases hne : w (j + n) = w j
  · exact hne
  · exfalso
    have key : ∀ a b, a < b → b ≤ n → w (j + a) ≠ w (j + b) := by
      intro a b hab hbn heq
      by_cases hb : b < n
      · have h := hd j (by omega) (j + a) (j + b) (by omega) (by omega) (by omega)
          (by omega) heq
        omega
      · by_cases ha : a = 0
        · have hb' : b = n := by omega
          rw [ha, hb', Nat.add_zero] at heq
          exact hne heq.symm
        · have h := hd (j + 1) (by omega) (j + a) (j + b) (by omega) (by omega) (by omega)
            (by omega) heq
          omega
    have hinj : Function.Injective (fun i : Fin (n + 1) => w (j + i.val)) := by
      intro x y hxy
      have hxy' : w (j + x.val) = w (j + y.val) := hxy
      by_cases hval : x.val = y.val
      · exact Fin.ext hval
      · exfalso
        rcases Nat.lt_or_gt_of_ne hval with h | h
        · exact key x.val y.val h (Nat.le_of_lt_succ y.isLt) hxy'
        · exact key y.val x.val h (Nat.le_of_lt_succ x.isLt) hxy'.symm
    have hcard := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin, Fintype.card_fin] at hcard
    omega

/-- Full aligned windows at `n` successive phases force period `n` on the interval. -/
theorem periodic_of_alignedFull (hn : 0 < n) {w : ℕ → Fin n} {len a : ℕ}
    (h : AlignedFull w len a) : ∀ j, j + n < len → w (j + n) = w j :=
  periodic_of_locallyDistinct (locallyDistinct_of_alignedFull hn h)

theorem eq_mod_of_periodic (hn : 0 < n) {w : ℕ → Fin n} {len : ℕ}
    (hper : ∀ j, j + n < len → w (j + n) = w j) : ∀ x, x < len → w x = w (x % n) := by
  have key : ∀ N x, x < N → x < len → w x = w (x % n) := by
    intro N
    induction N with
    | zero => intro x hx; exact absurd hx (Nat.not_lt_zero x)
    | succ N ih =>
      intro x hxN hx
      by_cases hxn : x < n
      · rw [Nat.mod_eq_of_lt hxn]
      · have h1 : x - n + n = x := by omega
        have h2 := hper (x - n) (by omega)
        have h3 := Nat.add_mod_right (x - n) n
        rw [h1] at h2 h3
        exact h2.trans ((ih (x - n) (by omega) (by omega)).trans (congrArg w h3.symm))
  exact fun x hx => key (x + 1) x (Nat.lt_succ_self x) hx

theorem eq_of_mod_eq (hn : 0 < n) {w : ℕ → Fin n} {len : ℕ}
    (hper : ∀ j, j + n < len → w (j + n) = w j) {x y : ℕ} (hx : x < len) (hy : y < len)
    (h : x % n = y % n) : w x = w y :=
  (eq_mod_of_periodic hn hper x hx).trans
    ((congrArg w h).trans (eq_mod_of_periodic hn hper y hy).symm)

theorem ne_of_mod_ne (hn : 0 < n) {w : ℕ → Fin n} {len : ℕ} (hd : LocallyDistinct w len)
    (hlen : n ≤ len) {x y : ℕ} (hx : x < len) (hy : y < len) (h : x % n ≠ y % n) :
    w x ≠ w y := by
  intro hxy
  have hper := periodic_of_locallyDistinct hd
  have hxy' : w (x % n) = w (y % n) :=
    (eq_mod_of_periodic hn hper x hx).symm.trans (hxy.trans (eq_mod_of_periodic hn hper y hy))
  have hx' := Nat.mod_lt x hn
  have hy' := Nat.mod_lt y hn
  exact h (hd 0 (by omega) (x % n) (y % n) (Nat.zero_le _) (by omega) (Nat.zero_le _)
    (by omega) hxy')

/-! ## Anchors -/

theorem dvd_of_add_mod_eq {A s : ℕ} (h : (A + s) % n = A % n) : n ∣ s := by
  have e1 := Nat.div_add_mod A n
  have e2 := Nat.div_add_mod (A + s) n
  have e3 : n * (A / n) + s = n * ((A + s) / n) := by omega
  exact (Nat.dvd_add_right (Nat.dvd_mul_right n (A / n))).1
    (by rw [e3]; exact Nat.dvd_mul_right n ((A + s) / n))

/-- A left anchor at `i` and a right anchor at old position `q + c + t` in the same residue
class cannot both keep their owner when the right group shifts by `s` with `n ∤ s`. -/
theorem pair_changed (hn : 0 < n) {P Q : ℕ → Fin n} {q c s i t : ℕ}
    (hP : ∀ j, j + n < 2 * q + c → P (j + n) = P j)
    (hQ : LocallyDistinct Q (2 * q + c + s)) (hq : n ≤ q) (hs : ¬ n ∣ s)
    (hi : i < q) (ht : t < q) (hres : (q + c + t) % n = i % n) :
    P i ≠ Q i ∨ P (q + c + t) ≠ Q (q + c + s + t) := by
  by_cases h1 : P i = Q i
  · refine Or.inr fun h2 => ?_
    have hPP : P i = P (q + c + t) := eq_of_mod_eq hn hP (by omega) (by omega) hres.symm
    have hQQ : Q i = Q (q + c + s + t) := h1.symm.trans (hPP.trans h2)
    refine ne_of_mod_ne hn hQ (by omega) (x := i) (y := q + c + s + t) (by omega) (by omega)
      ?_ hQQ
    intro hmod
    have e : q + c + t + s = q + c + s + t := by omega
    exact hs (dvd_of_add_mod_eq (A := q + c + t)
      (by rw [e]; exact hmod.symm.trans hres.symm))
  · exact Or.inl h1

/-- Left anchors (index `i`, position `i` before and after) whose owner changes. -/
def leftChanged (P Q : ℕ → Fin n) (q : ℕ) : Finset ℕ :=
  Finset.filter (fun i => P i ≠ Q i) (Finset.range q)

/-- Right anchors (index `i`, position `q + c + i` before and `q + c + s + i` after) whose
owner changes. -/
def rightChanged (P Q : ℕ → Fin n) (q c s : ℕ) : Finset ℕ :=
  Finset.filter (fun i => P (q + c + i) ≠ Q (q + c + s + i)) (Finset.range q)

theorem mem_leftChanged {P Q : ℕ → Fin n} {q i : ℕ} :
    i ∈ leftChanged P Q q ↔ i < q ∧ P i ≠ Q i := by
  unfold leftChanged
  exact ⟨fun h => ⟨Finset.mem_range.1 (Finset.mem_filter.1 h).1, (Finset.mem_filter.1 h).2⟩,
    fun h => Finset.mem_filter.2 ⟨Finset.mem_range.2 h.1, h.2⟩⟩

theorem mem_rightChanged {P Q : ℕ → Fin n} {q c s i : ℕ} :
    i ∈ rightChanged P Q q c s ↔ i < q ∧ P (q + c + i) ≠ Q (q + c + s + i) := by
  unfold rightChanged
  exact ⟨fun h => ⟨Finset.mem_range.1 (Finset.mem_filter.1 h).1, (Finset.mem_filter.1 h).2⟩,
    fun h => Finset.mem_filter.2 ⟨Finset.mem_range.2 h.1, h.2⟩⟩

theorem card_preimage_le (N : ℕ) (A : Finset ℕ) {σ : ℕ → ℕ} (hσ : ∀ i j, σ i = σ j → i = j) :
    (Finset.filter (fun m => σ m ∈ A) (Finset.range N)).card ≤ A.card := by
  refine Finset.card_le_card_of_injOn σ ?_ ?_
  · intro m hm
    exact Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hm)).2
  · intro i _ j _ h
    exact hσ i j h

theorem card_cover {N : ℕ} {A B : Finset ℕ} {σ τ : ℕ → ℕ}
    (hσ : ∀ i j, σ i = σ j → i = j) (hτ : ∀ i j, τ i = τ j → i = j)
    (h : ∀ m, m < N → σ m ∈ A ∨ τ m ∈ B) : N ≤ A.card + B.card := by
  have hcover : Finset.range N ⊆
      Finset.filter (fun m => σ m ∈ A) (Finset.range N) ∪
        Finset.filter (fun m => τ m ∈ B) (Finset.range N) := by
    intro m hm
    rcases h m (Finset.mem_range.1 hm) with h' | h'
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hm, h'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hm, h'⟩)
  have h1 := Finset.card_le_card hcover
  have h2 := Finset.card_union_le (Finset.filter (fun m => σ m ∈ A) (Finset.range N))
    (Finset.filter (fun m => τ m ∈ B) (Finset.range N))
  have h3 := card_preimage_le N A hσ
  have h4 := card_preimage_le N B hτ
  rw [Finset.card_range] at h1
  omega

/-- **Anchor shift.**  If the word before (`q` left anchors, `c` middle goods, `q` right
anchors) and the word after (`s` further middle goods, `n ∤ s`) are both locally distinct,
then at least `q / n` anchors change owner. -/
theorem anchors_changed (hn : 2 ≤ n) {P Q : ℕ → Fin n} {q c s : ℕ} (hs : ¬ n ∣ s)
    (hP : LocallyDistinct P (2 * q + c)) (hQ : LocallyDistinct Q (2 * q + c + s)) :
    q / n ≤ (leftChanged P Q q).card + (rightChanged P Q q c s).card := by
  have hn0 : 0 < n := by omega
  have hPper := periodic_of_locallyDistinct hP
  have hρ := Nat.mod_lt (q + c) hn0
  have hq := Nat.mul_div_le q n
  refine card_cover (σ := fun m => (q + c) % n + n * m) (τ := fun m => n * m) ?_ ?_ ?_
  · intro i j h
    have h' : (q + c) % n + n * i = (q + c) % n + n * j := h
    exact Nat.eq_of_mul_eq_mul_left hn0 (Nat.add_left_cancel h')
  · intro i j h
    have h' : n * i = n * j := h
    exact Nat.eq_of_mul_eq_mul_left hn0 h'
  · intro m hm
    have h1 : n * (m + 1) ≤ n * (q / n) := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hm)
    have h2 := Nat.left_distrib n m 1
    have hres : (q + c + n * m) % n = ((q + c) % n + n * m) % n :=
      (Nat.add_mul_mod_self_left (q + c) n m).trans
        ((Nat.add_mul_mod_self_left ((q + c) % n) n m).trans (Nat.mod_mod (q + c) n)).symm
    have hi : (q + c) % n + n * m < q := by omega
    have ht : n * m < q := by omega
    rcases pair_changed hn0 hPper hQ (by omega) hs hi ht hres with h | h
    · exact Or.inl (mem_leftChanged.2 ⟨hi, h⟩)
    · exact Or.inr (mem_rightChanged.2 ⟨ht, h⟩)

/-! ## Endpoints for `q = n * k` -/

/-- **Endpoint.**  Words `P` (before) and `Q` (after) on one interval with `n * k` anchors on
each side, each with full aligned windows at `n` successive phases, and `s` extra middle goods
with `n ∤ s`: at least `k` anchors change owner. -/
theorem anchor_shift (hn : 2 ≤ n) {P Q : ℕ → Fin n} {k c s a b : ℕ} (hs : ¬ n ∣ s)
    (hP : AlignedFull P (2 * (n * k) + c) a) (hQ : AlignedFull Q (2 * (n * k) + c + s) b) :
    k ≤ (leftChanged P Q (n * k)).card + (rightChanged P Q (n * k) c s).card := by
  have hn0 : 0 < n := by omega
  have h := anchors_changed hn hs (locallyDistinct_of_alignedFull hn0 hP)
    (locallyDistinct_of_alignedFull hn0 hQ)
  rwa [Nat.mul_div_cancel_left k hn0] at h

/-- The case of OP-4470: exactly one extra middle good. -/
theorem anchor_shift_one (hn : 2 ≤ n) {P Q : ℕ → Fin n} {k c a b : ℕ}
    (hP : AlignedFull P (2 * (n * k) + c) a) (hQ : AlignedFull Q (2 * (n * k) + c + 1) b) :
    k ≤ (leftChanged P Q (n * k)).card + (rightChanged P Q (n * k) c 1).card :=
  anchor_shift hn (fun h => by have h' := Nat.le_of_dvd (by omega) h; omega) hP hQ

/-- The same endpoint stated for observed allocations by global rank: `g` is the group of `n`
observations before the middle insertion and `g'` the group after it. -/
theorem anchor_shift_observed (hn : 2 ≤ n) {g g' : ℕ → ℕ → Fin n} {k c a b : ℕ}
    (hg : Observed g a (2 * (n * k) + c)) (hg' : Observed g' b (2 * (n * k) + c + 1)) :
    k ≤ (leftChanged (fun j => g 0 (a + j)) (fun j => g' 0 (b + j)) (n * k)).card +
      (rightChanged (fun j => g 0 (a + j)) (fun j => g' 0 (b + j)) (n * k) c 1).card :=
  anchor_shift_one hn (alignedFull_of_observed hg) (alignedFull_of_observed hg')

/-! ## Checks: the hypotheses are satisfiable, and `n ∤ s` cannot be dropped -/

/-- The alternating word for `n = 2`. -/
def alt (j : ℕ) : Fin 2 := ⟨j % 2, Nat.mod_lt j (by omega)⟩

theorem alt_locallyDistinct (len : ℕ) : LocallyDistinct alt len := by
  intro j _ x y hx1 hx2 hy1 hy2 hxy
  have h : x % 2 = y % 2 := congrArg Fin.val hxy
  omega

/-- `anchor_shift_one` applies non-vacuously (`n = 2`, `k = 1`, `c = 0`). -/
example : 1 ≤ (leftChanged alt alt (2 * 1)).card + (rightChanged alt alt (2 * 1) 0 1).card :=
  anchor_shift_one (Nat.le_refl 2) (alignedFull_of_locallyDistinct 0 (alt_locallyDistinct _))
    (alignedFull_of_locallyDistinct 0 (alt_locallyDistinct _))

/-- With `s = n = 2` no anchor changes, although both words are locally distinct. -/
example : (leftChanged alt alt 2).card + (rightChanged alt alt 2 0 2).card = 0 := by decide

end AnchorShift

#print axioms AnchorShift.WindowDistinct
#print axioms AnchorShift.LocallyDistinct
#print axioms AnchorShift.AlignedFull
#print axioms AnchorShift.Observed
#print axioms AnchorShift.exists_phase
#print axioms AnchorShift.locallyDistinct_of_alignedFull
#print axioms AnchorShift.alignedFull_of_locallyDistinct
#print axioms AnchorShift.alignedFull_of_observed
#print axioms AnchorShift.periodic_of_locallyDistinct
#print axioms AnchorShift.periodic_of_alignedFull
#print axioms AnchorShift.eq_mod_of_periodic
#print axioms AnchorShift.eq_of_mod_eq
#print axioms AnchorShift.ne_of_mod_ne
#print axioms AnchorShift.dvd_of_add_mod_eq
#print axioms AnchorShift.pair_changed
#print axioms AnchorShift.leftChanged
#print axioms AnchorShift.rightChanged
#print axioms AnchorShift.mem_leftChanged
#print axioms AnchorShift.mem_rightChanged
#print axioms AnchorShift.card_preimage_le
#print axioms AnchorShift.card_cover
#print axioms AnchorShift.anchors_changed
#print axioms AnchorShift.anchor_shift
#print axioms AnchorShift.anchor_shift_one
#print axioms AnchorShift.anchor_shift_observed
#print axioms AnchorShift.alt
#print axioms AnchorShift.alt_locallyDistinct
