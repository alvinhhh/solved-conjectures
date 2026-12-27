import SingleCrossing
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Max

/-! Changes of stable sets and genuine exchanges between full committees. -/

namespace SingleCrossing

variable {V C : Type*} [LinearOrder V] [LinearOrder C] {n : ℕ}

/-- A marked voter occupies one of the first r positive multiples of q in one-based indexing. -/
def marks (S : Profile (Fin n) C) (q r : ℕ) : Set C :=
  {z | ∃ j : ℕ, 0 < j ∧ j ≤ r ∧ ∃ i : Fin n, i.val + 1 = j * q ∧ Top S i z Set.univ}

/-- No candidate has q supporters who prefer it to the entire committee. -/
def CountStable (S : Profile (Fin n) C) (q : ℕ) (D : Set C) : Prop :=
  ∀ c, {i | Beats S i c D}.ncard < q

/-- One step introduces at most one candidate. Only introductions cost a unit. -/
inductive Forward (R : Profile V C) (W : V → V → Prop) (k : ℕ) :
    Set C → Set C → ℕ → Prop where
  | move {D E : Set C} {l : ℕ} :
      D.ncard ≤ k → E.ncard ≤ k → Stable R W D → Stable R W E →
      (E \ D).ncard ≤ 1 → (E \ D).ncard ≤ l → Forward R W k D E l
  | join {D E F : Set C} {l h : ℕ} : Forward R W k D E l → Forward R W k E F h →
      Forward R W k D F (l + h)

/-- A walk with exactly the indicated number of one-for-one exchanges. -/
inductive Exchange (R : Profile V C) (W : V → V → Prop) (k : ℕ) :
    Set C → Set C → ℕ → Prop where
  | stay {D : Set C} : D.ncard = k → Stable R W D → Exchange R W k D D 0
  | step {D E : Set C} : D.ncard = k → E.ncard = k → Stable R W D → Stable R W E →
      (D \ E).ncard = 1 → (E \ D).ncard = 1 → Exchange R W k D E 1
  | join {D E F : Set C} {l h : ℕ} : Exchange R W k D E l → Exchange R W k E F h →
      Exchange R W k D F (l + h)

end SingleCrossing

/-! Installing unrestricted favourites in the reverse order of reservation. -/

namespace SingleCrossing

variable {C : Type*} [LinearOrder C]

section

variable {n q k r : ℕ}
  {S : Profile (Fin n) C} {F B : Set C}

private theorem marks_zero (S : Profile (Fin n) C) (q : ℕ) : marks S q 0 = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro a ⟨j, hj, bound, _⟩
  exact (Nat.not_le_of_gt hj) bound

private theorem marks_mono {u : ℕ} (h : r ≤ u) : marks S q r ⊆ marks S q u := by
  rintro a ⟨j, hj, bound, witness⟩
  exact ⟨j, hj, bound.trans h, witness⟩

private theorem last_slot {a : C} (ha : a ∈ marks S q r \ marks S q (r - 1)) :
    ∃ i : Fin n, i.val + 1 = r * q ∧ Top S i a Set.univ := by
  obtain ⟨j, hj, bound, witness⟩ := ha.1
  rcases lt_or_eq_of_le bound with before | rfl
  · exact (ha.2 ⟨j, hj, by omega, witness⟩).elim
  · exact witness

private theorem forward_end {m : ℕ} (path : Forward S (Window q) k F B m) :
    B.ncard ≤ k ∧ Stable S (Window q) B := by
  induction path with
  | move _ size _ stable _ _ => exact ⟨size, stable⟩
  | join _ _ _ last => exact last

private theorem marks_count [Finite C] (S : Profile (Fin n) C) (q r : ℕ) :
    (marks S q r).ncard =
      (marks S q (r - 1)).ncard + (marks S q r \ marks S q (r - 1)).ncard := by
  rw [Nat.add_comm, Set.ncard_sdiff_add_ncard_of_subset (marks_mono (Nat.sub_le r 1))]

end

variable [Finite C] [Nonempty C] {n q k r d : ℕ}
  {S : Profile (Fin n) C} {F B : Set C}

/-- Only the favourite at the last slot can be new, and it may already be marked. -/
private theorem marks_gain (S : Profile (Fin n) C) (q r : ℕ) :
    (marks S q r \ marks S q (r - 1)).ncard ≤ 1 := by
  rw [Set.ncard_le_one_iff_subset_singleton]
  rcases (marks S q r \ marks S q (r - 1)).eq_empty_or_nonempty with empty | ⟨a, ha⟩
  · rw [empty]
    exact ⟨Classical.arbitrary C, Set.empty_subset _⟩
  obtain ⟨i, hi, ta⟩ := last_slot ha
  refine ⟨a, ?_⟩
  intro b hb
  obtain ⟨j, hj, tb⟩ := last_slot hb
  have eq : j = i := Fin.ext (by omega)
  subst j
  show b = a
  by_contra ne
  exact pref_asymm (tb.2 a (Set.mem_univ _) (Ne.symm ne)) (ta.2 b (Set.mem_univ _) ne)

/-- The first r slots mark at most r distinct candidates, even if some slots are absent. -/
theorem marks_card (S : Profile (Fin n) C) (q r : ℕ) : (marks S q r).ncard ≤ r := by
  induction r with
  | zero => rw [marks_zero, Set.ncard_empty]
  | succ r ih =>
    rw [marks_count S q (r + 1)]
    exact Nat.add_le_add ih (marks_gain S q (r + 1))

private theorem mark_at (S : Profile (Fin n) C) (hq : 0 < q) {j : ℕ}
    (hj : 0 < j) (bound : j ≤ r) (inside : j * q ≤ n) :
    ∃ i : Fin n, i.val + 1 = j * q ∧ ∃ a ∈ marks S q r, Top S i a Set.univ := by
  have pos := Nat.mul_pos hj hq
  let i : Fin n := ⟨j * q - 1, by omega⟩
  have hi : i.val + 1 = j * q := Nat.sub_add_cancel pos
  obtain ⟨a, top⟩ := exists_top S i (Set.toFinite Set.univ) Set.univ_nonempty
  exact ⟨i, hi, a, ⟨j, hj, bound, i, hi, top⟩, top⟩

/-- A blocking window must start strictly after the first r multiples in one-based indexing. -/
private theorem marked_start {c : C} {s t : Fin n} (hq : 0 < q) (hw : Window q s t)
    (block : Blocks S c (marks S q r) s t) : r * q ≤ s.val := by
  by_contra! early
  have bound : s.val / q + 1 ≤ r := (Nat.div_lt_iff_lt_mul hq).mpr early
  have lower : s.val < (s.val / q + 1) * q := by
    rw [Nat.succ_mul]
    exact Nat.lt_div_mul_add hq
  have upper : (s.val / q + 1) * q ≤ t.val + 1 := by
    unfold Window at hw
    rw [Nat.succ_mul, ← hw]
    exact Nat.add_le_add (Nat.div_mul_le_self s.val q) le_rfl
  obtain ⟨i, hi, a, ha, top⟩ := mark_at S hq (Nat.succ_pos _) bound (upper.trans t.isLt)
  have si : s ≤ i := Nat.le_of_lt_succ (lt_of_lt_of_eq lower hi.symm)
  have it : i ≤ t := Nat.le_of_succ_le_succ (hi.le.trans upper)
  have win := block.2 i si it a ha
  rcases eq_or_ne c a with eq | ne
  · subst c
    exact S.irrefl i a win
  · exact pref_asymm win (top.2 c (Set.mem_univ _) ne)

/-- With enough slots, every window contains a voter whose favourite is marked. -/
theorem marks_stable (S : Profile (Fin n) C) (hq : 0 < q) (cap : n / q ≤ k) :
    Stable S (Window q) (marks S q k) := by
  intro c s t hw block
  have late := marked_start hq hw block
  have room : n < (k + 1) * q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_of_le cap)
  rw [Nat.succ_mul] at room
  unfold Window at hw
  omega

/-- On a later window the last marked voter exists. Its favourite is either the
reservation itself or a later candidate whose win over the reservation persists. -/
private theorem replace_reserved {z : C} {y : Fin n} (hq : 0 < q) (hr : 0 < r)
    (hy : y.val + 1 ≤ r * q) (dom : ∀ l, y ≤ l → ∀ b, b < z → S.pref l z b)
    (old : Stable S (Window q) (insert z B ∪ marks S q (r - 1))) :
    Stable S (Window q) (B ∪ marks S q r) := by
  intro c s t hw block
  have late := marked_start hq hw (blocks_subset block Set.subset_union_right)
  obtain ⟨x, hx, a, ha, top⟩ := mark_at S hq hr le_rfl (late.trans (Nat.le_of_lt s.isLt))
  have yx : y ≤ x := Nat.le_of_succ_le_succ (hy.trans hx.ge)
  have xs : x ≤ s := Nat.le_of_lt (hx.le.trans late)
  have za : z ≤ a := le_of_not_gt fun lt =>
    pref_asymm (dom x yx a lt) (top.2 z (Set.mem_univ _) lt.ne')
  apply old c s t hw
  rw [Set.insert_union]
  refine ⟨block.1, ?_⟩
  intro i hsi hit u hu
  have win := block.2 i hsi hit
  rcases Set.mem_insert_iff.mp hu with eq | kept
  · subst u
    have ca := win a (Or.inr ha)
    rcases eq_or_lt_of_le za with eq | lt
    · exact eq.symm ▸ ca
    · exact S.trans ca (S.right (xs.trans hsi) lt (top.2 z (Set.mem_univ _) lt.ne))
  · exact win u (Set.union_subset_union Set.Subset.rfl (marks_mono (Nat.sub_le r 1)) kept)

/-- Charge the increase in the number of distinct marks. Every other member of
the target already belongs to the previous endpoint. -/
private theorem append_mark {D : Set C}
    (path : Forward S (Window q) k F D (marks S q (r - 1)).ncard)
    (kept : B ∪ marks S q (r - 1) ⊆ D) (size : B.ncard + r ≤ k)
    (st : Stable S (Window q) (B ∪ marks S q r)) :
    Forward S (Window q) k F (B ∪ marks S q r) (marks S q r).ncard := by
  obtain ⟨oldSize, oldStable⟩ := forward_end path
  have newSize : (B ∪ marks S q r).ncard ≤ k :=
    (Set.ncard_union_le _ _).trans ((Nat.add_le_add le_rfl (marks_card S q r)).trans size)
  have sub : (B ∪ marks S q r) \ D ⊆ marks S q r \ marks S q (r - 1) := by
    rintro a ⟨ha, hn⟩
    exact ⟨Or.resolve_left ha (fun h => hn (kept (Or.inl h))), fun h => hn (kept (Or.inr h))⟩
  have cost := Set.ncard_le_ncard sub
  rw [marks_count S q r]
  exact .join path (.move oldSize newSize oldStable st (cost.trans (marks_gain S q r)) cost)

private theorem fill_empty (st : Stable S (Window q) B) (size : B.ncard + r ≤ k) :
    Forward S (Window q) k B (B ∪ marks S q r) (marks S q r).ncard := by
  induction r with
  | zero =>
    rw [marks_zero, Set.union_empty, Set.ncard_empty]
    have bound : B.ncard ≤ k := by omega
    refine .move bound bound st st ?_ ?_ <;> simp
  | succ r ih =>
    exact append_mark (ih (by omega)) Set.Subset.rfl size (stable_superset st Set.subset_union_left)

/-- Fill the unused slots first, then replace the reservations in reverse order. -/
theorem install (hq : 0 < q) (st : Stable S (Window q) F) (slots : Reservations S q B r F d)
    (size : B.ncard + r ≤ k) :
    Forward S (Window q) k F (B ∪ marks S q r) (marks S q r).ncard := by
  induction slots with
  | stop => exact fill_empty st size
  | @reserve B F r d z y hr _ hy dom _ ih =>
    have smaller : (insert z B).ncard + (r - 1) ≤ k := by
      have := Set.ncard_insert_le z B
      omega
    have path := ih st smaller
    exact append_mark path (Set.union_subset_union (Set.subset_insert z B) Set.Subset.rfl)
      size (replace_reserved hq hr hy dom (forward_end path).2)

end SingleCrossing

/-! Lifting changes of stable sets to exchanges of full committees. -/

namespace SingleCrossing

variable {V C : Type*} [LinearOrder V] [LinearOrder C]

/-- Reversal preserves the exact number of exchanges. -/
theorem exchange_reverse [Finite C] {R : Profile V C} {W : V → V → Prop}
    {D E : Set C} {k l : ℕ} (path : Exchange R W k D E l) : Exchange R W k E D l := by
  induction path with
  | stay d st => exact .stay d st
  | step d e sd se removed added => exact .step e d se sd added removed
  | join _ _ left right =>
    rw [Nat.add_comm]
    exact .join right left

variable [Finite C] {R : Profile V C} {W : V → V → Prop}
    {D E K A : Set C} {k l : ℕ}

private theorem forward_subset (st : Stable R W E) (sub : E ⊆ D) (size : D.ncard ≤ k) :
    Forward R W k D E 0 := by
  have zero : (E \ D).ncard = 0 := by rw [Set.sdiff_eq_empty.mpr sub, Set.ncard_empty]
  exact .move size ((Set.ncard_le_ncard sub).trans size) (stable_superset st sub) st
    (zero.le.trans (Nat.zero_le _)) zero.le

private theorem insert_bound {α : Type*} {S T : Set α} (x : α) (sub : S ⊆ T) :
    (insert x S \ T).ncard ≤ 1 := by
  have h : insert x S \ T ⊆ {x} := by
    intro y hy
    exact Set.mem_singleton_iff.mpr
      ((Set.mem_insert_iff.mp hy.1).resolve_right fun hs => hy.2 (sub hs))
  exact (Set.ncard_le_ncard h).trans_eq (Set.ncard_singleton x)

/-- Every intermediate set on a route respects the initial capacity bound. -/
theorem route_forward (path : Route R W D E l) (size : D.ncard ≤ k) :
    Forward R W k D E l := by
  induction path with
  | stay st => exact forward_subset st (by rfl) size
  | drop _ _ st => exact forward_subset st (Set.subset_insert _ _) size
  | @swap F b e hb _ sd se =>
    have small : (insert e F).ncard ≤ k := by
      rw [Set.ncard_insert_of_notMem hb] at size
      exact (Set.ncard_insert_le e F).trans size
    have one := insert_bound e (Set.subset_insert b F)
    exact .move size small sd se one one
  | join first _ left right =>
    exact .join (left size) (right ((route_size first).trans size))

/-- Follow the forward path, exchanging only when the next set is missing a member. -/
theorem lift_forward (path : Forward R W k D E l) (sub : D ⊆ A) (size : A.ncard = k) :
    ∃ (B : Set C) (m : ℕ), E ⊆ B ∧ B.ncard = k ∧ m ≤ l ∧ Exchange R W k A B m := by
  induction path generalizing A with
  | @move D E l _ small sd se one cost =>
    have sa := stable_superset sd sub
    by_cases inside : E ⊆ A
    · exact ⟨A, 0, inside, size, Nat.zero_le _, .stay size sa⟩
    obtain ⟨x, hx, missing⟩ := Set.not_subset.mp inside
    have introduced : x ∈ E \ D := ⟨hx, fun h => missing (sub h)⟩
    have pay : 1 ≤ (E \ D).ncard := Nat.pos_of_ne_zero (Set.ncard_ne_zero_of_mem introduced)
    have spare : ¬ A ⊆ E := by
      intro h
      exact inside (Set.eq_of_subset_of_ncard_le h (small.trans size.ge)).symm.subset
    obtain ⟨y, hy, outside⟩ := Set.not_subset.mp spare
    let B := insert x (A \ {y})
    have covers : E ⊆ B := by
      intro z hz
      by_cases kept : z ∈ A
      · refine Set.mem_insert_of_mem x ⟨kept, ?_⟩
        intro h
        exact outside ((Set.mem_singleton_iff.mp h) ▸ hz)
      have unique : (E \ D).Subsingleton := Set.ncard_le_one_iff_subsingleton.mp one
      exact Set.mem_insert_iff.mpr (.inl (unique ⟨hz, fun h => kept (sub h)⟩ introduced))
    have full : B.ncard = k := by
      have fresh : x ∉ A \ {y} := fun h => missing h.1
      unfold B
      rw [Set.ncard_insert_of_notMem fresh, Set.ncard_sdiff_singleton_add_one hy, size]
    have added : (B \ A).ncard = 1 := by
      have mem : x ∈ B \ A := ⟨Set.mem_insert _ _, missing⟩
      exact le_antisymm (insert_bound x Set.sdiff_subset)
        (Nat.pos_of_ne_zero (Set.ncard_ne_zero_of_mem mem))
    have removed : (A \ B).ncard = 1 := by
      rw [(Set.ncard_eq_ncard_iff_ncard_sdiff_eq_ncard_sdiff
        (Set.toFinite A) (Set.toFinite B)).mp (size.trans full.symm), added]
    exact ⟨B, 1, covers, full, pay.trans cost,
      .step size full sa (stable_superset se covers) removed added⟩
  | join _ _ left right =>
    obtain ⟨B, m, mid, full, firstCost, first⟩ := @left A sub size
    obtain ⟨F, n, last, finish, lastCost, tail⟩ := @right B mid full
    exact ⟨F, m + n, last, finish, Nat.add_le_add firstCost lastCost, .join first tail⟩

private theorem forward_union (st : Stable R W K) (F : Set C) (fin : F.Finite)
    (size : (K ∪ F).ncard ≤ k) : Forward R W k K (K ∪ F) F.ncard := by
  induction F, fin using Set.Finite.induction_on with
  | empty =>
    rw [Set.union_empty] at size ⊢
    rw [Set.ncard_empty]
    exact forward_subset st (by rfl) size
  | @insert x F hx _ ih =>
    rw [Set.union_insert] at size ⊢
    rw [Set.ncard_insert_of_notMem hx]
    have prev := (Set.ncard_le_ncard_insert x (K ∪ F)).trans size
    have before : Stable R W (K ∪ F) := stable_superset st Set.subset_union_left
    have after := stable_superset before (Set.subset_insert x (K ∪ F))
    have one : (insert x (K ∪ F) \ (K ∪ F)).ncard ≤ 1 := insert_bound x (by rfl)
    exact .join (ih prev) (.move prev size before after one one)

/-- Lift the successive additions of the target's members outside the common stable set. -/
theorem exchange_core (st : Stable R W K) (s1 : K ⊆ D) (s2 : K ⊆ E)
    (d : D.ncard = k) (e : E.ncard = k) :
    ∃ m, m + K.ncard ≤ k ∧ Exchange R W k D E m := by
  have bound : (K ∪ (E \ K)).ncard ≤ k := by rw [Set.union_sdiff_cancel s2, e]
  have path := forward_union st (E \ K) (Set.toFinite _) bound
  rw [Set.union_sdiff_cancel s2] at path
  obtain ⟨B, m, sub, full, cost, walk⟩ := lift_forward path s1 d
  have eq : E = B := Set.eq_of_subset_of_ncard_le sub (full.trans e.symm).le
  subst B
  exact ⟨m, (Nat.add_le_add_right cost K.ncard).trans_eq
    ((Set.ncard_sdiff_add_ncard_of_subset s2).trans e), walk⟩

end SingleCrossing

/-!
# Local stability on single-crossing profiles

We first pass from a count of supporters to intervals. We lift the paths with
reservations to actual exchanges and connect two padded copies of the marked
set. The final theorem takes an unlabelled candidate set and the interval
condition on the voters preferring one candidate to another.
-/

namespace SingleCrossing
variable {C : Type*} {n q k : ℕ} {D E : Set C}

section Ordered
variable [LinearOrder C] {S : Profile (Fin n) C}

theorem count_iff_window (hq : 0 < q) :
    CountStable S q D ↔ Stable S (Window q) D := by
  classical
  constructor
  · intro st c s t win block
    have small := st c
    rw [Set.ncard_eq_toFinset_card'] at small
    have sub : Finset.Icc s t ⊆ {i | Beats S i c D}.toFinset := by
      intro i hi
      obtain ⟨lo, hi'⟩ := Finset.mem_Icc.mp hi
      exact Set.mem_toFinset.mpr (block.2 i lo hi')
    have bound := (Finset.card_le_card sub).trans_lt small
    rw [Fin.card_Icc] at bound
    unfold Window at win
    omega
  · intro st c
    rw [Set.ncard_eq_toFinset_card']
    let A := {i | Beats S i c D}.toFinset
    change A.card < q
    by_contra notSmall
    have large := Nat.le_of_not_gt notSmall
    have ha : A.Nonempty := Finset.card_pos.mp (hq.trans_le large)
    obtain ⟨s, hs, lo⟩ := A.exists_min_image Fin.val ha
    obtain ⟨t, ht, hi⟩ := A.exists_max_image Fin.val ha
    have sub : A ⊆ Finset.Icc s t := by
      intro i h
      exact Finset.mem_Icc.mpr ⟨lo i h, hi i h⟩
    have bound := large.trans (Finset.card_le_card sub)
    rw [Fin.card_Icc] at bound
    let u : Fin n := ⟨s.val + q - 1, by omega⟩
    have left : s ≤ u := by change s.val ≤ s.val + q - 1; omega
    have right : u ≤ t := by change s.val + q - 1 ≤ t.val; omega
    have win : Window q s u := by change s.val + q = s.val + q - 1 + 1; omega
    apply st c s u win
    refine ⟨left, ?_⟩
    intro i li iu
    exact beats_between li (iu.trans right) (Set.mem_toFinset.mp hs) (Set.mem_toFinset.mp ht)

variable [Finite C] [Nonempty C]

theorem stable_extension (S : Profile (Fin n) C) (hq : 0 < q) (cap : n / q ≤ k)
    (enough : k ≤ Nat.card C) : ∃ D : Set C, D.ncard = k ∧ CountStable S q D := by
  have upper : k ≤ (Set.univ : Set C).ncard := by simpa using enough
  obtain ⟨D, sub, _, size⟩ := Set.exists_subsuperset_card_eq
    (Set.subset_univ (marks S q k)) (marks_card S q k) upper
  exact ⟨D, size, (count_iff_window hq).mpr (stable_superset (marks_stable S hq cap) sub)⟩

theorem reach_marked (hq : 0 < q) (cap : n / q ≤ k) (size : D.ncard = k)
    (st : Stable S (Window q) D) :
    ∃ F m, marks S q k ⊆ F ∧ F.ncard = k ∧
      m ≤ k + (marks S q k).ncard ∧ Exchange S (Window q) k D F m := by
  obtain ⟨G, l, d, sg, budget, length, slots, route⟩ := reserve_committee hq cap size.le st
  have path := install hq sg slots (k := k) (by simp)
  rw [Set.empty_union] at path
  obtain ⟨F, m, sub, sz, bound, ex⟩ :=
    lift_forward ((route_forward route size.le).join path) (Set.Subset.rfl) size
  exact ⟨F, m, sub, sz, by omega, ex⟩

theorem exchange_diameter (hq : 0 < q) (cap : n / q ≤ k)
    (d : D.ncard = k) (e : E.ncard = k)
    (sd : CountStable S q D) (se : CountStable S q E) :
    ∃ l, l ≤ 3 * k + (marks S q k).ncard ∧ Exchange S (Window q) k D E l := by
  obtain ⟨D', a, subD, d', lenD, pD⟩ := reach_marked hq cap d ((count_iff_window hq).mp sd)
  obtain ⟨E', b, subE, e', lenE, pE⟩ := reach_marked hq cap e ((count_iff_window hq).mp se)
  obtain ⟨m, lenM, pM⟩ := exchange_core (marks_stable S hq cap) subD subE d' e'
  exact ⟨a + m + b, by omega, (pD.join pM).join (exchange_reverse pE)⟩

end Ordered

/-- A path of exactly l single exchanges. Each vertex is a committee satisfying P. -/
inductive Walk (P : Set C → Prop) (k : ℕ) : Set C → Set C → ℕ → Prop where
  | stay {D : Set C} : D.ncard = k → P D → Walk P k D D 0
  | step {D E : Set C} : D.ncard = k → E.ncard = k → P D → P E →
      (D \ E).ncard = 1 → (E \ D).ncard = 1 → Walk P k D E 1
  | join {D E F : Set C} {l h : ℕ} : Walk P k D E l → Walk P k E F h → Walk P k D F (l + h)

theorem window_to_walk [LinearOrder C] {S : Profile (Fin n) C} {P : Set C → Prop} {l : ℕ}
    (hq : 0 < q) (rule : ∀ A, CountStable S q A → P A)
    (p : Exchange S (Window q) k D E l) : Walk P k D E l := by
  have tr : ∀ A, Stable S (Window q) A → P A :=
    fun A st => rule A ((count_iff_window hq).mpr st)
  induction p with
  | stay d st => exact .stay d (tr _ st)
  | step d e sd se drop add => exact .step d e (tr _ sd) (tr _ se) drop add
  | join _ _ a b => exact a.join b

/-- A count of b voters reaches the quota iff bk ≥ n. -/
theorem below_quota (hk : 0 < k) (b n : ℕ) :
    b < (n + k - 1) / k ↔ b * k < n := by
  have div := Nat.div_lt_iff_lt_mul hk (x := n + k - 1) (y := b + 1)
  rw [Nat.succ_mul] at div
  omega

/-- Exactly the strict rankings and the single-crossing interval property. -/
structure Rankings (n : ℕ) (C : Type*) where
  pref : Fin n → C → C → Prop
  irrefl : ∀ i c, ¬ pref i c c
  trans : ∀ {i c d e}, pref i c d → pref i d e → pref i c e
  total : ∀ {i c d}, c ≠ d → pref i c d ∨ pref i d c
  between : ∀ {i j t c d}, i ≤ j → j ≤ t → pref i c d → pref t c d → pref j c d

/-- No outside candidate beats every member for a quota of voters. -/
def Local (R : Rankings n C) (k : ℕ) (D : Set C) : Prop :=
  ∀ c, c ∉ D → {i | ∀ d ∈ D, R.pref i c d}.ncard * k < n

/-- The single-crossing result for an arbitrary positive integer threshold. -/
theorem connected_for_quota [Finite C] [Nonempty C] (R : Rankings n C)
    (hn : 0 < n) (hq : 0 < q) (cap : n / q ≤ k) (enough : k ≤ Nat.card C)
    (P : Set C → Prop)
    (spec : ∀ A, P A ↔ ∀ c, {i | ∀ d ∈ A, R.pref i c d}.ncard < q) :
    (∃ A : Set C, A.ncard = k ∧ P A) ∧
    ∀ A B : Set C, A.ncard = k → B.ncard = k → P A → P B →
      ∃ l, l ≤ 4 * k ∧ Walk P k A B l := by
  classical
  let z : Fin n := ⟨0, hn⟩
  let earlier (c : C) := {d | R.pref z d c}
  let rank (c : C) := (earlier c).ncard
  have lt : ∀ c d, R.pref z c d → rank c < rank d := by
    intro c d cd
    apply Set.ncard_lt_ncard (s := earlier c) (t := earlier d)
    exact ⟨fun _ h => R.trans h cd, fun sub => R.irrefl z c (sub cd)⟩
  have inj : Function.Injective rank := by
    intro c d eq
    by_contra ne
    rcases R.total (i := z) ne with cd | dc
    · exact (lt c d cd).ne eq
    · exact (lt d c dc).ne eq.symm
  let inst : LinearOrder C := LinearOrder.lift' rank inj
  have right : ∀ {i j : Fin n} {c d : C}, i ≤ j → c < d → R.pref i d c → R.pref j d c := by
    intro i j c d ij cd dc
    have first : R.pref z c d := (R.total cd.ne).resolve_right fun h =>
      (show rank c < rank d from cd).not_ge (lt d c h).le
    exact (R.total cd.ne.symm).resolve_right fun h =>
      R.irrefl i d (R.trans dc (R.between (show z ≤ i from Nat.zero_le _) ij first h))
  let S : Profile (Fin n) C := ⟨R.pref, R.irrefl, R.trans, R.total, right⟩
  have same (A : Set C) : P A ↔ CountStable S q A := spec A
  constructor
  · obtain ⟨A, sz, st⟩ := stable_extension S hq cap enough
    exact ⟨A, sz, (same A).mpr st⟩
  · intro A B a b sa sb
    obtain ⟨l, len, p⟩ := exchange_diameter hq cap a b ((same A).mp sa) ((same B).mp sb)
    have mk := marks_card S q k
    exact ⟨l, by omega, window_to_walk hq (fun D => (same D).mpr) p⟩

/-- All positive integer thresholds with floor(n/q) ≤ k are allowed. -/
theorem stable_committees_connected [Finite C] [Nonempty C] (R : Rankings n C)
    (hn : 0 < n) (hq : 0 < q) (cap : n / q ≤ k) (enough : k ≤ Nat.card C) :
    let P := fun A : Set C => ∀ c, {i | ∀ d ∈ A, R.pref i c d}.ncard < q
    (∃ A : Set C, A.ncard = k ∧ P A) ∧
    ∀ A B : Set C, A.ncard = k → B.ncard = k → P A → P B →
      ∃ l, l ≤ 4 * k ∧ Walk P k A B l :=
  connected_for_quota R hn hq cap enough _ (fun _ => Iff.rfl)

/-- For the original threshold n/k, the local-stability graph is nonempty and
any two of its committees are connected by at most 4k one-for-one exchanges. -/
theorem local_stability_connected [Finite C] [Nonempty C] (R : Rankings n C)
    (hn : 0 < n) (hk : 0 < k) (enough : k ≤ Nat.card C) :
    (∃ A : Set C, A.ncard = k ∧ Local R k A) ∧
    ∀ A B : Set C, A.ncard = k → B.ncard = k → Local R k A → Local R k B →
      ∃ l, l ≤ 4 * k ∧ Walk (Local R k) k A B l := by
  let q := (n + k - 1) / k
  have hq : 0 < q := (below_quota hk 0 n).mpr (by simpa using hn)
  have ceil : n ≤ q * k := by
    by_contra bad
    have fail := Nat.lt_of_not_ge bad
    exact (Nat.lt_irrefl q) ((below_quota hk q n).mpr fail)
  have cap : n / q ≤ k := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hq, Nat.succ_mul, Nat.mul_comm k q]
    omega
  apply connected_for_quota R hn hq cap enough
  intro A
  constructor
  · intro st c
    by_cases mem : c ∈ A
    · have emp : {i | ∀ d ∈ A, R.pref i c d} = ∅ :=
        Set.eq_empty_of_forall_notMem (fun i h => R.irrefl i c (h c mem))
      rw [emp, Set.ncard_empty]
      exact hq
    · exact (below_quota hk _ _).mpr (st c mem)
  · intro st c _
    exact (below_quota hk _ _).mp (st c)

end SingleCrossing
