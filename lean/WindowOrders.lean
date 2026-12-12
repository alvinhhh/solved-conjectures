import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Interval.Finset.Fin
import Lean.Elab.Tactic.Omega

/-!
Permutations are rankings of physical positions. The external positions start at
zero, while ranks start at one. An out-of-range position has the sentinel rank zero.
-/

namespace PackingCutoff
open Finset

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def rank {n : ℕ} (p : Perm n) (x : ℕ) : ℕ :=
  if h : x < n then (p ⟨x,h⟩).val + 1 else 0

variable {n l : ℕ}

theorem rank_at (p : Perm n) (x : Fin n) : rank p x.val = (p x).val + 1 := by
  simp [rank, x.isLt]

theorem rank_pos (p : Perm n) {x : ℕ} (hx : x < n) : 0 < rank p x := by
  rw [rank, dite_eq_left hx]
  exact Nat.succ_pos _

theorem rank_le (p : Perm n) {x : ℕ} (hx : x < n) : rank p x ≤ n := by
  rw [rank, dite_eq_left hx]
  exact (p ⟨x, hx⟩).isLt

theorem rank_inj (p : Perm n) {x y : ℕ} (hx : x < n) (hy : y < n)
    (h : rank p x = rank p y) : x = y := by
  rw [rank, dite_eq_left hx, rank, dite_eq_left hy] at h
  have he : p ⟨x, hx⟩ = p ⟨y, hy⟩ := Fin.ext (Nat.succ.inj h)
  exact congrArg Fin.val (p.injective he)

theorem rank_lt_val (p : Perm n) (x y : Fin n) :
    rank p x.val < rank p y.val ↔ p x < p y := by
  rw [rank_at, rank_at]
  exact Nat.succ_lt_succ_iff

/-- The rank minus one counts exactly the positions with a smaller rank. -/
private theorem count_preceding (p : Perm n) (x : Fin n) :
    (univ.filter fun y => p y < p x).card = (p x).val := by
  have h : (univ.filter fun y => p y < p x).image p = Iio (p x) := by
    ext z
    rw [mem_image, mem_Iio]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (mem_filter.mp hy).2
    · intro hz
      obtain ⟨y, rfl⟩ := p.surjective z
      exact ⟨y, mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩
  rw [← card_image_of_injective _ p.injective, h, Fin.card_Iio]

/-- A permutation is determined by the strict comparisons of all its ranks. -/
theorem perm_ext {p q : Perm n}
    (h : ∀ x < n, ∀ y < n, rank p x < rank p y ↔ rank q x < rank q y) : p = q := by
  apply Equiv.ext
  intro x
  apply Fin.ext
  rw [← count_preceding p x, ← count_preceding q x]
  apply congrArg Finset.card
  ext y
  rw [mem_filter, mem_filter]
  exact and_congr_right fun _ =>
    (rank_lt_val p y x).symm.trans ((h _ y.isLt _ x.isLt).trans (rank_lt_val q y x))

/-- Label the first n positions by distinct keys in any linear order.
Standardizing the keys gives an ordinary permutation of n ranks. -/
theorem standardize {β : Type*} [LinearOrder β] (n : ℕ) (key : ℕ → β)
    (hinj : ∀ x < n, ∀ y < n, key x = key y → x = y) :
    ∃ p : Perm n, ∀ x < n, ∀ y < n, rank p x < rank p y ↔ key x < key y := by
  let before (x : ℕ) := (range n).filter fun z => key z < key x
  have bound (x : ℕ) (hx : x < n) : (before x).card < n := by
    have hs : before x ⊂ range n := by
      refine ⟨filter_subset _ _, ?_⟩
      intro h
      exact (lt_irrefl (key x)) (mem_filter.mp (h (mem_range.mpr hx))).2
    exact (card_lt_card hs).trans_eq (card_range _)
  have inc (x y : ℕ) (hx : x < n) (h : key x < key y) :
      (before x).card < (before y).card := by
    apply card_lt_card
    constructor
    · intro z hz
      obtain ⟨hz, hz'⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz, hz'.trans h⟩
    · intro hs
      have hx' : x ∈ before y := mem_filter.mpr ⟨mem_range.mpr hx, h⟩
      exact (lt_irrefl (key x)) (mem_filter.mp (hs hx')).2
  let f : Fin n → Fin n := fun x => ⟨(before x.val).card, bound _ x.isLt⟩
  have hf : Function.Injective f := by
    intro x y he
    have h : (before x.val).card = (before y.val).card := congrArg Fin.val he
    rcases lt_trichotomy (key x.val) (key y.val) with hlt | heq | hgt
    · exact ((inc _ _ x.isLt hlt).ne h).elim
    · exact Fin.ext (hinj _ x.isLt _ y.isLt heq)
    · exact ((inc _ _ y.isLt hgt).ne h.symm).elim
  let p := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩)
  refine ⟨p, ?_⟩
  intro x hx y hy
  rw [rank, dite_eq_left hx, rank, dite_eq_left hy, Nat.succ_lt_succ_iff]
  change (before x).card < (before y).card ↔ _
  refine ⟨fun h => ?_, inc x y hx⟩
  by_contra hne
  have hs : before y ⊆ before x := by
    intro z hz
    obtain ⟨hz, hz'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz, hz'.trans_le (le_of_not_gt hne)⟩
  exact (not_lt.mpr (card_le_card hs)) h

/-- Read l consecutive positions starting at offset d, retaining relative order. -/
def Agrees (p : Perm n) (d : ℕ) (q : Perm l) : Prop :=
  ∀ x < l, ∀ y < l, rank p (d+x) < rank p (d+y) ↔ rank q x < rank q y

private theorem exists_restriction (p : Perm n) (d l : ℕ) (h : d+l ≤ n) :
    ∃ q : Perm l, Agrees p d q := by
  obtain ⟨q, hq⟩ := standardize l (fun x => rank p (d+x))
    (fun x hx y hy he => Nat.add_left_cancel (rank_inj p (x := d+x) (y := d+y)
      (by omega) (by omega) he))
  exact ⟨q, fun x hx y hy => (hq x hx y hy).symm⟩

noncomputable def restrict (p : Perm n) (d l : ℕ) (h : d+l ≤ n) : Perm l :=
  (exists_restriction p d l h).choose

theorem restrict_agrees (p : Perm n) (d l : ℕ) (h : d+l ≤ n) :
    Agrees p d (restrict p d l h) :=
  (exists_restriction p d l h).choose_spec

theorem restrict_eq_iff (p : Perm n) (d : ℕ) (h : d+l ≤ n) (q : Perm l) :
    restrict p d l h = q ↔ Agrees p d q := by
  constructor
  · rintro rfl
    exact restrict_agrees p d l h
  · intro hq
    apply perm_ext
    intro x hx y hy
    exact ((restrict_agrees p d l h) x hx y hy).symm.trans (hq x hx y hy)

theorem Agrees.trans {k d e : ℕ} {p : Perm n} {q : Perm l} {s : Perm k}
    (hpq : Agrees p d q) (hqs : Agrees q e s) (he : e+k ≤ l) :
    Agrees p (d+e) s := by
  intro x hx y hy
  rw [Nat.add_assoc, Nat.add_assoc d e y]
  exact (hpq (e+x) (by omega) (e+y) (by omega)).trans (hqs x hx y hy)

end PackingCutoff

#print axioms PackingCutoff.rank_at
#print axioms PackingCutoff.rank_pos
#print axioms PackingCutoff.rank_le
#print axioms PackingCutoff.rank_inj
#print axioms PackingCutoff.rank_lt_val
#print axioms PackingCutoff.perm_ext
#print axioms PackingCutoff.standardize
#print axioms PackingCutoff.restrict_agrees
#print axioms PackingCutoff.restrict_eq_iff
#print axioms PackingCutoff.Agrees.trans
