import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Committee stability and common rows

R i c is the set of names that voter i ranks below c. A violation
contains a rectangle of voters and committee members. We use lower
bounds on both sizes throughout, so no tie or divisibility condition
is necessary.
-/

namespace StabilityComplexity
open Finset

variable {V C : Type} [DecidableEq V] [DecidableEq C]

def Block (R : V → C → Finset C) (W : Finset C) (c : C) (a d : ℕ) : Prop :=
  ∃ D ⊆ W, d ≤ D.card ∧ ∃ S : Finset V, a ≤ S.card ∧ ∀ i ∈ S, D ⊆ R i c

def Stable (R : V → C → Finset C) (W : Finset C) (a d : ℕ) : Prop :=
  ∀ c ∉ W, ¬ Block R W c a d

def Rectangle (A : V → Finset C) (data : Finset V) (T : Finset C) (K L : ℕ) : Prop :=
  ∃ Y ⊆ T, K ≤ Y.card ∧ ∃ S ⊆ data, L ≤ S.card ∧ ∀ i ∈ S, Y ⊆ A i

omit [DecidableEq V] in
theorem stable_iff {R : V → C → Finset C} {W : Finset C} {a d : ℕ} :
    Stable R W a d ↔
      ∀ c ∉ W, ∀ S : Finset V, a ≤ S.card → ∀ D ⊆ W, d ≤ D.card →
        ∃ i ∈ S, ∃ y ∈ D, y ∉ R i c := by
  constructor
  · intro h c hc S hs D hd hn
    by_contra! bad
    exact h c hc ⟨D, hd, hn, S, hs, fun i hi y hy => bad i hi y hy⟩
  · rintro h c hc ⟨D, hd, hn, S, hs, lower⟩
    obtain ⟨i, hi, y, hy, no⟩ := h c hc S hs D hd hn
    exact no (lower i hi hy)

private theorem outside_count {α : Type} [DecidableEq α] (W U : Finset α) :
    W.card ≤ (W \ U).card + U.card := by
  refine (card_le_card ?_).trans (card_union_le (W \ U) U)
  intro x hx
  by_cases hu : x ∈ U
  · exact mem_union_right _ hu
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hu⟩)

/-- The voters who can help the distinguished outsider consist of
unrestricted votes and rows of the input matrix. -/
structure Encoding (R : V → C → Finset C) (A : V → Finset C) (c : C)
    (F X pad : Finset C) (pass data : Finset V) (a d K L : ℕ) : Prop where
  fixed : pad ⊆ F
  separated : Disjoint F X
  valid : ∀ i ∈ data, A i ⊆ X
  voters : Disjoint pass data
  row_count : pass.card + L = a
  col_count : pad.card + K = d
  row_pos : 0 < L
  col_pos : 0 < K
  first : ∀ i ∈ pass, F ∪ X ⊆ R i c
  matrix : ∀ i ∈ data, R i c = pad ∪ A i
  last : ∀ i ∉ pass, i ∉ data → R i c = ∅

variable {R : V → C → Finset C} {A : V → Finset C} {c : C}
  {F H Z X pad W T : Finset C} {pass data : Finset V} {a d K L t b : ℕ}

theorem Encoding.block_iff (e : Encoding R A c F X pad pass data a d K L)
    (ht : T ⊆ X) : Block R (F ∪ T) c a d ↔ Rectangle A data T K L := by
  have lc := e.row_count
  have kc := e.col_count
  have hl := e.row_pos
  have hk := e.col_pos
  constructor
  · rintro ⟨D, hd, hn, S, hs, lower⟩
    have su : S \ pass ⊆ data := by
      intro i hi
      obtain ⟨his, hip⟩ := mem_sdiff.mp hi
      by_contra h
      have emp := lower i his
      rw [e.last i hip h] at emp
      have := card_le_card emp
      simp only [card_empty] at this
      omega
    have rows : L ≤ (S \ pass).card := by
      have := outside_count S pass
      omega
    have cols : K ≤ (D \ pad).card := by
      have := outside_count D pad
      omega
    have hits (i) (hi : i ∈ S \ pass) : D \ pad ⊆ A i := by
      intro y hy
      obtain ⟨hyD, hyP⟩ := mem_sdiff.mp hy
      have h := lower i (mem_sdiff.mp hi).1 hyD
      rw [e.matrix i (su hi)] at h
      exact (mem_union.mp h).resolve_left hyP
    obtain ⟨i, hi⟩ := card_pos.mp (hl.trans_le rows)
    refine ⟨D \ pad, ?_, cols, S \ pass, su, rows, hits⟩
    intro y hy
    exact (mem_union.mp (hd (mem_sdiff.mp hy).1)).resolve_left
      (fun h => disjoint_left.mp e.separated h (e.valid i (su hi) (hits i hi hy)))
  · rintro ⟨Y, hy, cols, S, su, rows, hits⟩
    have sep : Disjoint pad Y := e.separated.mono e.fixed (hy.trans ht)
    have dis : Disjoint pass S := e.voters.mono_right su
    refine ⟨pad ∪ Y, union_subset_union e.fixed hy, ?_, pass ∪ S, ?_, ?_⟩
    · rw [card_union_of_disjoint sep]
      omega
    · rw [card_union_of_disjoint dis]
      omega
    intro i hi
    rcases mem_union.mp hi with hp | hs
    · exact (union_subset_union e.fixed (hy.trans ht)).trans (e.first i hp)
    · rw [e.matrix i (su hs)]
      exact union_subset_union (Subset.refl _) (hits i hs)

omit [DecidableEq V] in
/-- A candidate whose possible predecessors on a qualifying group,
together with the candidate, fit into b names is compulsory. -/
theorem forced {x : C} {U : Finset V} {B : Finset C}
    (h : Stable R W a (t + 1)) (hw : W.card = b + t)
    (large : a ≤ U.card) (small : B.card ≤ b) (hx : x ∈ B)
    (above : ∀ i ∈ U, ∀ y ∉ B, y ∈ R i x) : x ∈ W := by
  by_contra bad
  refine h x bad ⟨W \ B.erase x, sdiff_subset, ?_, U, large, ?_⟩
  · have := outside_count W (B.erase x)
    have := card_erase_add_one hx
    omega
  intro i hi y hy
  obtain ⟨yw, ye⟩ := mem_sdiff.mp hy
  exact above i hi y fun yb => ye (mem_erase.mpr ⟨fun eq => bad (eq ▸ yw), yb⟩)

/-! ## Rotations of a cyclic list -/

/-- Sum of the next j gaps after index i on the periodic list. -/
def span (g : ℕ → ℕ) (i j : ℕ) : ℕ :=
  ∑ h ∈ range j, g (i + 1 + h)

private theorem roll (g : ℕ → ℕ) (i j : ℕ) :
    (∑ h ∈ range j, g (i + h)) + g (i + j) =
    (∑ h ∈ range j, g (i + 1 + h)) + g i := by
  have a := sum_range_succ (fun h => g (i + h)) j
  have b := sum_range_succ' (fun h => g (i + h)) j
  rw [← a, b]
  simp only [add_zero, Nat.add_right_comm i 1, Nat.add_assoc]

private theorem periodic_sum {g : ℕ → ℕ} {x u : ℕ}
    (period : ∀ i, g (i + x) = g i) (total : ∑ i ∈ range x, g i = u)
    (i : ℕ) : ∑ h ∈ range x, g (i + h) = u := by
  induction i with
  | zero => simpa only [zero_add] using total
  | succ i ih =>
    have z := roll g i x
    rw [period] at z
    exact (Nat.add_right_cancel z).symm.trans ih

/-- The short window starts immediately after a nonunit gap. Index i
specifies the gap before its first selected name. -/
theorem short_span {g : ℕ → ℕ} {x u : ℕ} (hx : 0 < x) (hu : x < u)
    (pos : ∀ i, 0 < g i) (period : ∀ i, g (i + x) = g i)
    (total : ∑ i ∈ range x, g i = u) (w : ℕ) :
    ∃ i, 1 < g i ∧ x * span g i w ≤ w * u := by
  have some_gap : ∃ i, 1 < g i := by
    by_contra! bad
    have h : ∑ i ∈ range x, g i ≤ ∑ _i ∈ range x, 1 := sum_le_sum fun i _ => bad i
    rw [total, sum_const, card_range, Nat.nsmul_eq_mul, Nat.mul_one] at h
    exact hu.not_ge h
  obtain ⟨m, hm⟩ := some_gap
  by_contra! bad
  have long (i : ℕ) : w * u < x * span g (m + i) w := by
    induction i with
    | zero => exact bad m hm
    | succ i ih =>
      rw [← Nat.add_assoc]
      by_cases large : 1 < g (m + i + 1)
      · exact bad _ large
      have grow : span g (m + i) w ≤ span g (m + i + 1) w := by
        unfold span
        have l := roll g (m + i + 1) w
        have p := pos (m + i + 1 + w)
        omega
      exact ih.trans_le (Nat.mul_le_mul_left _ grow)
  have avg : ∑ i ∈ range x, span g (m + i) w = w * u := by
    unfold span
    rw [sum_comm]
    calc
      _ = ∑ _h ∈ range w, u := by
        refine sum_congr rfl fun h _ => ?_
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          periodic_sum period total (m + 1 + h)
      _ = _ := by rw [sum_const, card_range, Nat.nsmul_eq_mul]
  have lt : ∑ _i ∈ range x, w * u < ∑ i ∈ range x, x * span g (m + i) w :=
    sum_lt_sum (fun i _ => (long i).le) ⟨0, mem_range.mpr hx, long 0⟩
  rw [sum_const, card_range, Nat.nsmul_eq_mul, ← mul_sum, avg] at lt
  exact lt_irrefl _ lt

/-- Taking w = x-b, the number of good starts in a full rotation
is u-D, with D = 1 + the window length. -/
theorem rotation_bound {g : ℕ → ℕ} {x u : ℕ} (bp : 0 < b) (bx : b ≤ x)
    (hu : x < u) (pos : ∀ i, 0 < g i) (period : ∀ i, g (i + x) = g i)
    (total : ∑ i ∈ range x, g i = u) :
    ∃ i, 1 < g i ∧ b * u ≤ x * (u - (1 + span g i (x - b))) + x := by
  obtain ⟨i, hg, hs⟩ := short_span (bp.trans_le bx) hu pos period total (x - b)
  have eq : (x - b) * u + b * u = x * u := by
    rw [← Nat.add_mul, Nat.sub_add_cancel bx]
  have aux : x * u ≤ x * (u - (1 + span g i (x - b))) + x + x * span g i (x - b) := by
    simpa only [Nat.mul_one, Nat.mul_add, Nat.add_assoc] using
      Nat.mul_le_mul_left x (show u ≤ u - (1 + span g i (x - b)) + (1 + span g i (x - b)) from
        by omega)
  exact ⟨i, hg, by omega⟩

/-! ## Support margins -/

structure Sizes (k b u N L δ : ℕ) : Prop where
  quota : 2 ≤ b
  fits : b ≤ k
  sparse : 2 * k + N < u
  long : k * (N + k + 2) ≤ b * u
  threshold : 1 ≤ L
  rows : L ≤ N
  small : N < δ
  cap : 2 * δ ≤ u + N

variable {k u N δ x good : ℕ}

def votes (b u δ : ℕ) := (b - 1) * u + δ

private theorem previous (s : Sizes k b u N L δ) : (b - 1) * u + u = b * u := by
  have h : b - 1 + 1 = b := Nat.sub_add_cancel (by have := s.quota; omega)
  simpa only [Nat.add_mul, Nat.one_mul] using congrArg (fun j => j * u) h

theorem Sizes.base (s : Sizes k b u N L δ) :
    (b - 1) * u + N < votes b u δ ∧ b * (u - 1) ≥ votes b u δ ∧
    b * u - (δ - L) + N ≥ votes b u δ := by
  unfold votes
  have := previous s
  have := s.sparse
  have := s.fits
  have := s.cap
  have := s.small
  rw [Nat.mul_sub, Nat.mul_one]
  omega

theorem Sizes.many (s : Sizes k b u N L δ) (xp : 0 < x) (xk : x ≤ k)
    (bound : b * u ≤ x * good + x) :
    votes b u δ ≤ x * good ∧ votes b u δ ≤ (x+1) * good - (δ-L) := by
  have aux : x * (N + k + 2) ≤ x * (good + 1) := by
    rw [Nat.mul_add x good, Nat.mul_one]
    exact (Nat.mul_le_mul_right _ xk).trans (s.long.trans bound)
  have h := Nat.le_of_mul_le_mul_left aux xp
  have := previous s
  have := s.sparse
  have := s.cap
  rw [Nat.succ_mul]
  unfold votes
  omega

section Support

variable [Fintype V]

def support (R : V → C → Finset C) (x : C) (D : Finset C) : ℕ :=
  (univ.filter fun i => D ⊆ R i x).card

omit [DecidableEq V] in
theorem exact_block {y : C} :
    Block R W y a d ↔ ∃ D ⊆ W, D.card = d ∧ a ≤ support R y D := by
  constructor
  · rintro ⟨D, hd, dn, S, hs, low⟩
    obtain ⟨D', sub, size⟩ := exists_subset_card_eq dn
    refine ⟨D', sub.trans hd, size, hs.trans (card_le_card ?_)⟩
    exact fun i hi => mem_filter.mpr ⟨mem_univ _, sub.trans (low i hi)⟩
  · rintro ⟨D, hd, dn, enough⟩
    exact ⟨D, hd, dn.ge, univ.filter fun i => D ⊆ R i y, enough,
      fun i hi => (mem_filter.mp hi).2⟩

/-- Exact ballot counts on a committee using one label per class.
The special ballot edit adds δ-L votes exactly for targets containing e. -/
structure Ordinary (R : V → C → Finset C) (A : V → Finset C) (c e : C)
    (F T pad : Finset C) (data : Finset V) (b u d K L δ : ℕ) : Prop where
  distinct : Disjoint F T
  padding : pad ⊆ F
  designated : e ∈ pad
  outside : c ∉ F ∪ T
  disjoint : ∀ i ∈ data, Disjoint (A i) F
  width : pad.card + K = d
  threshold : 0 < L
  active : L ≤ data.card
  sparse : data.card < δ
  other : ∀ y ∉ F ∪ T, y ≠ c → ∀ D ⊆ F ∪ T, D.card = d →
    support R y D ≤ (b - 1) * u + data.card
  tally : ∀ D ⊆ F ∪ T, D.card = d →
    support R c D = (b - 1) * u + (if e ∈ D then δ - L else 0) +
      (data.filter fun i => D ⊆ pad ∪ A i).card

omit [DecidableEq V] in
theorem Ordinary.iff_no_rectangle {e : C}
    (o : Ordinary R A c e F T pad data b u d K L δ) :
    Stable R (F ∪ T) (votes b u δ) d ↔ ¬ Rectangle A data T K L := by
  have rows := o.active
  have few := o.sparse
  have width := o.width
  constructor
  · rintro stable ⟨Y, yt, yk, S, sub, enough, hit⟩
    obtain ⟨Y', subY, cardY⟩ := exists_subset_card_eq yk
    let D := pad ∪ Y'
    have inside : D ⊆ F ∪ T := union_subset_union o.padding (subY.trans yt)
    have size : D.card = d := by
      rw [show D = pad ∪ Y' from rfl, card_union_of_disjoint
        (o.distinct.mono o.padding (subY.trans yt)), cardY, width]
    apply stable c o.outside
    apply exact_block.mpr
    refine ⟨D, inside, size, ?_⟩
    have counts : L ≤ (data.filter fun i => D ⊆ pad ∪ A i).card := by
      refine enough.trans (card_le_card ?_)
      exact fun i hi => mem_filter.mpr ⟨sub hi,
        union_subset_union (Subset.refl _) (subY.trans (hit i hi))⟩
    have mark : e ∈ D := mem_union_left _ o.designated
    rw [o.tally D inside size, ite_eq_left mark]
    unfold votes
    omega
  · intro good y hy bl
    obtain ⟨D, sub, size, total⟩ := exact_block.mp bl
    unfold votes at total
    by_cases yc : y = c
    · subst y
      rw [o.tally D sub size] at total
      let S := data.filter fun i => D ⊆ pad ∪ A i
      have sd : S ⊆ data := filter_subset _ _
      have enough : L ≤ S.card := by
        dsimp only [S]
        split at total <;> omega
      have hit (i) (hi : i ∈ S) : D \ pad ⊆ A i := by
        intro z hz
        obtain ⟨zd, zp⟩ := mem_sdiff.mp hz
        exact (mem_union.mp ((mem_filter.mp hi).2 zd)).resolve_left zp
      obtain ⟨i, hi⟩ := card_pos.mp (o.threshold.trans_le enough)
      apply good
      refine ⟨D \ pad, ?_, ?_, S, sd, enough, hit⟩
      · intro z hz
        exact (mem_union.mp (sub (mem_sdiff.mp hz).1)).resolve_left
          (disjoint_left.mp (o.disjoint i (sd hi)) (hit i hi hz))
      · have := outside_count D pad
        omega
    · have := o.other y hy yc D sub size
      omega

omit [DecidableEq V] in
theorem ring_blocks (s : Sizes k b u N L δ) {g : ℕ → ℕ}
    (bx : b ≤ x) (xk : x ≤ k) (pos : ∀ i, 0 < g i)
    (period : ∀ i, g (i + x) = g i) (total : ∑ i ∈ range x, g i = u)
    (starts : ∀ i, 1 < g i → ∃ v ∉ W, ∃ D ⊆ W, D.card = d ∧
      let good := u - (1 + span g i (x - b))
      (x * good ≤ support R v D ∨ (x+1) * good - (δ-L) ≤ support R v D)) :
    ¬ Stable R W (votes b u δ) d := by
  have bp : 0 < b := by have := s.quota; omega
  have xu : x < u := by have := s.sparse; omega
  obtain ⟨i, gi, bound⟩ := rotation_bound bp bx xu pos period total
  obtain ⟨v, hv, D, hd, size, count⟩ := starts i gi
  obtain ⟨less, more⟩ := s.many (bp.trans_le bx) xk bound
  intro stable
  apply stable v hv
  exact exact_block.mpr ⟨D, hd, size, count.elim (less.trans ·) (more.trans ·)⟩

end Support

section Omission

variable [Fintype V] [Fintype C]

def eligible (R : V → C → Finset C) (d : ℕ) (x : C) : Finset V :=
  univ.filter fun i => d ≤ (R i x).card

def common (R : V → C → Finset C) (d : ℕ) (x : C) : Finset C :=
  (univ.erase x).filter fun y => ∀ i ∈ eligible R d x, y ∈ R i x

omit [DecidableEq V] in
theorem few_eligible (R : V → C → Finset C) (x : C)
    (h : (eligible R d x).card < a) : Stable R (univ.erase x) a d := by
  rintro y hy ⟨D, _, hn, S, hs, low⟩
  have eq : y = x := by
    by_contra bad
    exact hy (mem_erase.mpr ⟨bad, mem_univ y⟩)
  subst y
  have sub : S ⊆ eligible R d x :=
    fun i hi => mem_filter.mpr ⟨mem_univ _, hn.trans (card_le_card (low i hi))⟩
  exact h.not_ge (hs.trans (card_le_card sub))

theorem tight_eligible (R : V → C → Finset C) (x : C)
    (h : (eligible R d x).card = a) :
    Stable R (univ.erase x) a d ↔ (common R d x).card < d := by
  constructor
  · intro s
    by_contra! ge
    exact s x (notMem_erase _ _) ⟨common R d x, filter_subset _ _, ge,
      eligible R d x, h.ge, fun i hi y hy => (mem_filter.mp hy).2 i hi⟩
  · rintro lt y hy ⟨D, hd, hn, S, hs, low⟩
    have eq : y = x := by
      by_contra bad
      exact hy (mem_erase.mpr ⟨bad, mem_univ y⟩)
    subst y
    have sub : S ⊆ eligible R d x :=
      fun i hi => mem_filter.mpr ⟨mem_univ _, hn.trans (card_le_card (low i hi))⟩
    have eqs := eq_of_subset_of_card_le sub (h.le.trans hs)
    subst S
    have dc : D ⊆ common R d x := fun y hy =>
      mem_filter.mpr ⟨hd hy, fun i hi => low i hi hy⟩
    exact lt.not_ge (hn.trans (card_le_card dc))

omit [DecidableEq V] in
theorem eligible_sum (R : V → C → Finset C)
    (strict : ∀ i x y, y ∈ R i x → (R i y).card < (R i x).card)
    (count : Fintype.card C = b + d) :
    ∑ x, (eligible R d x).card ≤ Fintype.card V * b := by
  have cap (i : V) : (univ.filter fun x => d ≤ (R i x).card).card ≤ b := by
    let E := univ.filter fun x => d ≤ (R i x).card
    change E.card ≤ b
    by_cases emp : E.Nonempty
    · obtain ⟨x, hx, hmin⟩ := exists_min_image E (fun y => (R i y).card) emp
      have dis : Disjoint E (R i x) := disjoint_left.mpr fun y hy h =>
        (strict i x y h).not_ge (hmin y hy)
      have h := card_le_univ (E ∪ R i x)
      rw [card_union_of_disjoint dis, count] at h
      have low : d ≤ (R i x).card := (mem_filter.mp hx).2
      omega
    · rw [not_nonempty_iff_eq_empty.mp emp, card_empty]
      exact Nat.zero_le _
  calc
    ∑ x, (eligible R d x).card =
        ∑ i, (univ.filter fun x => d ≤ (R i x).card).card := by
      simp only [eligible, card_filter]
      rw [sum_comm]
    _ ≤ ∑ _i : V, b := sum_le_sum (fun i _ => cap i)
    _ = Fintype.card V * b := by rw [sum_const, card_univ, Nat.nsmul_eq_mul]

theorem omission_test (R : V → C → Finset C)
    (strict : ∀ i x y, y ∈ R i x → (R i y).card < (R i x).card)
    (count : Fintype.card C = b + d)
    (balance : Fintype.card V * b ≤ Fintype.card C * a) :
    (∃ x, Stable R (univ.erase x) a d) ↔
    (∃ x, (eligible R d x).card < a) ∨
      ((∀ x, (eligible R d x).card = a) ∧ ∃ x, (common R d x).card < d) := by
  constructor
  · rintro ⟨x, h⟩
    by_cases easy : ∃ y, (eligible R d y).card < a
    · exact Or.inl easy
    have lo (y) : a ≤ (eligible R d y).card := le_of_not_gt fun lt => easy ⟨y, lt⟩
    have all_eq (y) : (eligible R d y).card = a := by
      by_contra bad
      have lt : ∑ _i : C, a < ∑ z, (eligible R d z).card := sum_lt_sum
        (fun z _ => lo z) ⟨y, mem_univ _, lt_of_le_of_ne (lo y) (Ne.symm bad)⟩
      rw [sum_const, card_univ, Nat.nsmul_eq_mul] at lt
      exact lt.not_ge ((eligible_sum R strict count).trans balance)
    exact Or.inr ⟨all_eq, x, (tight_eligible R x (all_eq x)).mp h⟩
  · rintro (⟨x, h⟩ | ⟨all_eq, x, lt⟩)
    · exact ⟨x, few_eligible R x h⟩
    · exact ⟨x, (tight_eligible R x (all_eq x)).mpr lt⟩

end Omission

end StabilityComplexity

#print axioms StabilityComplexity.Block
#print axioms StabilityComplexity.Stable
#print axioms StabilityComplexity.Rectangle
#print axioms StabilityComplexity.stable_iff
#print axioms StabilityComplexity.Encoding
#print axioms StabilityComplexity.Encoding.block_iff
#print axioms StabilityComplexity.forced
#print axioms StabilityComplexity.span
#print axioms StabilityComplexity.short_span
#print axioms StabilityComplexity.rotation_bound
#print axioms StabilityComplexity.Sizes
#print axioms StabilityComplexity.votes
#print axioms StabilityComplexity.Sizes.base
#print axioms StabilityComplexity.Sizes.many
#print axioms StabilityComplexity.support
#print axioms StabilityComplexity.exact_block
#print axioms StabilityComplexity.Ordinary
#print axioms StabilityComplexity.Ordinary.iff_no_rectangle
#print axioms StabilityComplexity.ring_blocks
#print axioms StabilityComplexity.eligible
#print axioms StabilityComplexity.common
#print axioms StabilityComplexity.few_eligible
#print axioms StabilityComplexity.tight_eligible
#print axioms StabilityComplexity.eligible_sum
#print axioms StabilityComplexity.omission_test
