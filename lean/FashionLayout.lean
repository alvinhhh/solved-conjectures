import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section
namespace FashionThree
open scoped Classical

variable {I A : Type} [Fintype I]

/-- The counts in one part, or in one of its color classes. -/
structure Cell where
  qty : ℤ
  fan : ℤ

abbrev Game (I : Type) := I → Cell
abbrev Col (I : Type) := I → Cell

def size (g : Game I) : ℤ := ∑ i, (g i).qty
def deg (g : Game I) (i : I) : ℤ := size g - (g i).qty
def ext (x : Col I) (i : I) : ℤ := size x - (x i).qty

/-- Fans earn twice the same-color count minus the degree, and rebels its negative. -/
structure Allowed (d t a : ℤ) (r : Cell) : Prop where
  lower : 0 ≤ r.fan
  upper : r.fan ≤ r.qty
  pro : 0 < r.fan → d + t ≤ 2 * a
  con : r.fan < r.qty → 2 * a ≤ d - t

def Good (g : Game I) (t : ℤ) (x : Col I) : Prop :=
  ∀ i, Allowed (deg g i) t (ext x i) (x i)

def Active (x : Col I) : Prop := ∃ i, 0 < (x i).fan

structure Works [Fintype A] (g : Game I) (t : ℤ) (p : A → Col I) : Prop where
  total : ∀ i, ∑ a, (p a i).qty = (g i).qty
  fans : ∀ i, ∑ a, (p a i).fan = (g i).fan
  valid : ∀ a, Good g t (p a)

/-- The three columns may be empty. -/
def Fits (g : Game I) (t : ℤ) : Prop :=
  ∃ x y z : Col I, Good g t x ∧ Good g t y ∧ Good g t z ∧
    ∀ i, (x i).qty + (y i).qty + (z i).qty = (g i).qty ∧
           (x i).fan + (y i).fan + (z i).fan = (g i).fan

theorem Allowed.nonneg {d t a : ℤ} {r : Cell} (h : Allowed d t a r) : 0 ≤ r.qty :=
  h.lower.trans h.upper

theorem ext_le {x y : Col I} (h : ∀ i, (x i).qty ≤ (y i).qty) (i : I) : ext x i ≤ ext y i := by
  have h1 := Finset.sum_le_sum (s := Finset.univ.erase i)
    (fun j _ => h j)
  unfold ext size
  rw [← Finset.add_sum_erase Finset.univ (fun j => (x j).qty) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j => (y j).qty) (Finset.mem_univ i)]
  omega

theorem ext_nonneg {x : Col I} (h : ∀ i, 0 ≤ (x i).qty) (i : I) : 0 ≤ ext x i := by
  unfold ext size
  exact sub_nonneg.mpr (Finset.single_le_sum (f := fun j => (x j).qty)
    (fun j _ => h j) (Finset.mem_univ i))

theorem two_le {q : I → ℤ} {i j : I} (h : ∀ v, 0 ≤ q v) (hne : i ≠ j) :
    q i + q j ≤ ∑ v, q v := by
  have h1 := Finset.single_le_sum (f := q) (fun v _ => h v)
    (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩)
  rw [← Finset.add_sum_erase Finset.univ q (Finset.mem_univ i)]
  omega

theorem three_le {q : I → ℤ} {i j k : I} (h : ∀ v, 0 ≤ q v)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    q i + q j + q k ≤ ∑ v, q v := by
  have hm : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have hk : k ∈ (Finset.univ.erase i).erase j :=
    Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ _⟩⟩
  have h1 := Finset.single_le_sum (f := q) (fun v _ => h v) hk
  rw [← Finset.add_sum_erase Finset.univ q (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) q hm]
  omega

end FashionThree
end

noncomputable section
namespace FashionThree
open scoped Classical

variable {I A : Type} [Fintype I]

/-- A two-column allocation, allowing empty columns. -/
def PairFits (g : Game I) (t : ℤ) : Prop :=
  ∃ x y : Col I, Good g t x ∧ Good g t y ∧
    ∀ i, (x i).qty + (y i).qty = (g i).qty ∧
         (x i).fan + (y i).fan = (g i).fan

theorem bin_ext_add (g : Game I) (x y : Col I)
    (h : ∀ i, (x i).qty + (y i).qty = (g i).qty) (i : I) :
    ext x i + ext y i = deg g i := by
  have hs : size x + size y = size g := by
    unfold size
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => h j)
  have hi := h i
  unfold ext deg
  omega

/-- Outside the central interval the two columns must separate fans and rebels. -/
theorem bin_forced {D t a b q f : ℤ} {r s : Cell}
    (ht : t ≤ 0 ∨ 0 < q) (hab : a + b = D) (hr : Allowed D t a r) (hs : Allowed D t b s)
    (hq : r.qty + s.qty = q) (hf : r.fan + s.fan = f) :
    0 ≤ r.qty ∧ r.qty ≤ q ∧
      ((t ≤ 2 * a - D ∧ 2 * a - D ≤ -t) ∨
       (r.qty = f ∧ t ≤ 2 * a - D) ∨
       (r.qty = q - f ∧ 2 * a - D ≤ -t)) := by
  obtain ⟨hr0, hru, hrp, hrc⟩ := hr
  obtain ⟨hs0, hsu, hsp, hsc⟩ := hs
  refine ⟨by omega, by omega, ?_⟩
  by_cases hl : t ≤ 2 * a - D
  · by_cases hu : 2 * a - D ≤ -t
    · exact Or.inl ⟨hl, hu⟩
    · have hn : ¬ r.fan < r.qty := by
        intro h
        have := hrc h
        omega
      have hm : ¬ 0 < s.fan := by
        intro h
        have := hsp h
        omega
      exact Or.inr (Or.inl ⟨by omega, hl⟩)
  · have hn : ¬ 0 < r.fan := by
      intro h
      have := hrp h
      omega
    have hm : ¬ s.fan < s.qty := by
      intro h
      have := hsc h
      omega
    have hu : 2 * a - D ≤ -t := by
      by_contra hb
      have h1 : ¬ r.fan < r.qty := fun h => by have := hrc h; omega
      have h2 : ¬ 0 < s.fan := fun h => by have := hsp h; omega
      omega
    exact Or.inr (Or.inr ⟨by omega, hu⟩)

theorem bin_allowed {D t a q f : ℤ} (h0 : 0 ≤ f) (hu : f ≤ q)
    (hp : 0 < f → D + t ≤ 2 * a) (hc : f < q → 2 * a ≤ D - t) :
    Allowed D t a ⟨q, f⟩ := ⟨h0, hu, hp, hc⟩

theorem bin_split {D t a q f v : ℤ}
    (hf : 0 ≤ f ∧ f ≤ q) (hv : 0 ≤ v) (hvq : v ≤ q)
    (h : (t ≤ 2 * a - D ∧ 2 * a - D ≤ -t) ∨
         (v = f ∧ t ≤ 2 * a - D) ∨
         (v = q - f ∧ 2 * a - D ≤ -t)) :
    ∃ w : ℤ, Allowed D t a ⟨v, w⟩ ∧ Allowed D t (D - a) ⟨q - v, f - w⟩ := by
  obtain ⟨hf0, hfq⟩ := hf
  rcases h with ⟨hl, hu⟩ | ⟨he, hl⟩ | ⟨he, hu⟩
  · have hm : f - (q - v) ≤ min v f := le_min (by omega) (by omega)
    refine ⟨min v f, bin_allowed (le_min hv hf0) (min_le_left _ _) ?_ ?_,
      bin_allowed (sub_nonneg.mpr (min_le_right _ _)) (by omega) ?_ ?_⟩
    all_goals
      intro hcond
      omega
  · refine ⟨v, bin_allowed hv le_rfl ?_ ?_, bin_allowed (by omega) (by omega) ?_ ?_⟩
    all_goals
      intro hcond
      omega
  · refine ⟨0, bin_allowed le_rfl hv ?_ ?_, bin_allowed (by omega) (by omega) ?_ ?_⟩
    all_goals
      intro hcond
      omega

/-- Testing two columns requires only the first column's total in each part. -/
theorem pair_test {g : Game I} {t : ℤ}
    (hv : ∀ i, 0 ≤ (g i).fan ∧ (g i).fan ≤ (g i).qty) (ht : t ≤ 0 ∨ ∀ i, 0 < (g i).qty) :
    PairFits g t ↔ ∃ v : I → ℤ, ∀ i, 0 ≤ v i ∧ v i ≤ (g i).qty ∧
      (let d := 2 * ((∑ j, v j) - v i) - deg g i;
       (t ≤ d ∧ d ≤ -t) ∨
       (v i = (g i).fan ∧ t ≤ d) ∨
       (v i = (g i).qty - (g i).fan ∧ d ≤ -t)) := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    refine ⟨fun i => (x i).qty, ?_⟩
    intro i
    exact bin_forced (ht.imp_right (fun h => h i)) (bin_ext_add g x y (fun j => (hxy j).1) i)
      (hx i) (hy i) (hxy i).1 (hxy i).2
  · rintro ⟨v, h⟩
    let a : I → ℤ := fun i => (∑ j, v j) - v i
    have hlocal (i : I) : ∃ w : ℤ,
        Allowed (deg g i) t (a i) ⟨v i, w⟩ ∧
        Allowed (deg g i) t (deg g i - a i) ⟨(g i).qty - v i, (g i).fan - w⟩ :=
      bin_split (D := deg g i) (t := t) (a := a i) (hv i) (h i).1 (h i).2.1 (h i).2.2
    let w : I → ℤ := fun i => Classical.choose (hlocal i)
    let x : Col I := fun i => ⟨v i, w i⟩
    let y : Col I := fun i => ⟨(g i).qty - v i, (g i).fan - w i⟩
    have hq (i : I) : (x i).qty + (y i).qty = (g i).qty := by
      change v i + ((g i).qty - v i) = (g i).qty
      omega
    refine ⟨x, y, ?_, ?_, ?_⟩
    · intro i
      exact (Classical.choose_spec (hlocal i)).1
    · intro i
      have hs : a i + ext y i = deg g i := bin_ext_add g x y hq i
      have he : ext y i = deg g i - a i := by omega
      rw [he]
      exact (Classical.choose_spec (hlocal i)).2
    · intro i
      refine ⟨hq i, ?_⟩
      change w i + ((g i).fan - w i) = (g i).fan
      omega

end FashionThree
end

noncomputable section
namespace FashionThree
open scoped Classical

variable {I A : Type} [Fintype I]

def Feasible (g : Game I) (t : ℤ) (k : ℕ) : Prop :=
  ∃ p : Fin k → Col I, Works g t p

def pad_empty : Col I := fun _ => ⟨0, 0⟩

theorem pad_empty_good {g : Game I} {t : ℤ} : Good g t pad_empty := by
  intro i
  exact ⟨le_rfl, le_rfl, fun h => (lt_irrefl (0 : ℤ) h).elim,
    fun h => (lt_irrefl (0 : ℤ) h).elim⟩

def pad_cons {n : ℕ} (x : Col I) (p : Fin n → Col I) : Fin (n + 1) → Col I :=
  Fin.cons (α := fun _ => Col I) x p

theorem pad_valid {g : Game I} {t : ℤ} {n : ℕ} {x : Col I} {p : Fin n → Col I}
    (hx : Good g t x) (hp : ∀ a, Good g t (p a)) :
    ∀ a, Good g t (pad_cons x p a) := by
  intro a
  unfold pad_cons
  cases a using Fin.cases with
  | zero =>
    rw [Fin.cons_zero]
    exact hx
  | succ b =>
    rw [Fin.cons_succ]
    exact hp b

theorem pair_feasible {g : Game I} {t : ℤ} : Feasible g t 2 ↔ PairFits g t := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p 0, p 1, hp.valid 0, hp.valid 1, ?_⟩
    intro i
    simpa only [Fin.sum_univ_two] using And.intro (hp.total i) (hp.fans i)
  · rintro ⟨x, y, hx, hy, hxy⟩
    refine ⟨pad_cons x (fun _ : Fin 1 => y), ?_, ?_, pad_valid hx (fun _ => hy)⟩
    · intro i
      rw [Fin.sum_univ_two]
      exact (hxy i).1
    · intro i
      rw [Fin.sum_univ_two]
      exact (hxy i).2

theorem Fits.feasible {g : Game I} {t : ℤ} {k : ℕ} (h : Fits g t) (hk : 3 ≤ k) :
    Feasible g t k := by
  obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ := h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 3 n]
  change Feasible g t (n + 1 + 1 + 1)
  let p : Fin n → Col I := fun _ => pad_empty
  have hp : ∀ a, Good g t (p a) := fun _ => pad_empty_good
  refine ⟨pad_cons x (pad_cons y (pad_cons z p)), ?_, ?_,
    pad_valid hx (pad_valid hy (pad_valid hz hp))⟩
  · intro i
    simpa only [pad_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, p, pad_empty,
      Finset.sum_const_zero, add_zero, ← add_assoc] using (hxyz i).1
  · intro i
    simpa only [pad_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, p, pad_empty,
      Finset.sum_const_zero, add_zero, ← add_assoc] using (hxyz i).2

theorem PairFits.fits {g : Game I} {t : ℤ} (h : PairFits g t) : Fits g t := by
  obtain ⟨x, y, hx, hy, hxy⟩ := h
  refine ⟨x, y, pad_empty, hx, hy, pad_empty_good, ?_⟩
  intro i
  simpa only [pad_empty, add_zero] using hxy i

end FashionThree
end

noncomputable section
namespace FashionThree
open scoped Classical

variable {I A : Type} [Fintype I]

def bal_near (n a : ℤ) : Prop := n - 1 ≤ 2 * a ∧ 2 * a ≤ n + 1

/-- Round toward the column that currently has fewer entries. -/
theorem bal_step {n a : ℤ} (h : bal_near n a) (m : ℤ) :
    ∃ b : ℤ, bal_near m b ∧ bal_near (m + n) (b + a) := by
  unfold bal_near at *
  by_cases hd : n ≤ 2 * a
  · refine ⟨m / 2, ?_⟩
    omega
  · refine ⟨(m + 1) / 2, ?_⟩
    omega

theorem bal_halves {J : Type} (n : J → ℤ) (s : Finset J) :
    ∃ q : J → ℤ, (∀ i ∈ s, bal_near (n i) (q i)) ∧
      bal_near (∑ i ∈ s, n i) (∑ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, ?_, ?_⟩
    · simp
    · rw [Finset.sum_empty, Finset.sum_empty]
      unfold bal_near
      omega
  | @insert i s hi ih =>
    obtain ⟨q, hq, ht⟩ := ih
    obtain ⟨b, hb, hadd⟩ := bal_step ht (n i)
    let r : J → ℤ := fun j => if j = i then b else q j
    have hri : r i = b := by simp [r]
    have hrs : ∀ j ∈ s, r j = q j := by
      intro j hj
      have hji : j ≠ i := by
        rintro rfl
        exact hi hj
      exact ite_eq_right hji
    refine ⟨r, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hri]
        exact hb
      · rw [hrs j hj]
        exact hq j hj
    · have hs : (∑ j ∈ s, r j) = ∑ j ∈ s, q j := Finset.sum_congr rfl hrs
      rw [Finset.sum_insert hi, Finset.sum_insert hi, hri, hs]
      exact hadd

theorem bal_compl {n a b : ℤ} (ha : bal_near n a) (hab : a + b = n) :
    bal_near n b := by
  unfold bal_near at *
  omega

theorem bal_good {g : Game I} {x : Col I}
    (hv : ∀ i, 0 ≤ (x i).fan ∧ (x i).fan ≤ (x i).qty)
    (ht : bal_near (size g) (size x))
    (hr : ∀ i, bal_near (g i).qty (x i).qty) : Good g (-2) x := by
  intro i
  have hi := hr i
  unfold bal_near at ht hi
  refine ⟨(hv i).1, (hv i).2, ?_, ?_⟩ <;> intro _ <;> unfold deg ext <;> omega

/-- Two columns suffice for payoff at least −2, even when a column is empty. -/
theorem balanced {g : Game I} (hv : ∀ i, 0 ≤ (g i).fan ∧ (g i).fan ≤ (g i).qty) :
    ∃ x y : Col I, Good g (-2) x ∧ Good g (-2) y ∧
      ∀ i, (x i).qty + (y i).qty = (g i).qty ∧ (x i).fan + (y i).fan = (g i).fan := by
  obtain ⟨q, hq, ht⟩ := bal_halves (fun i => (g i).qty) Finset.univ
  let x : Col I := fun i => ⟨q i, min (g i).fan (q i)⟩
  let y : Col I := fun i => ⟨(g i).qty - q i, (g i).fan - (x i).fan⟩
  have hrow : ∀ i, bal_near (g i).qty (x i).qty := fun i => hq i (Finset.mem_univ i)
  have htot : bal_near (size g) (size x) := ht
  have hsplit : ∀ i, (x i).qty + (y i).qty = (g i).qty ∧
      (x i).fan + (y i).fan = (g i).fan := by
    intro i
    dsimp only [x, y]
    omega
  have hsize : size x + size y = size g := by
    unfold size
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (hsplit i).1)
  have hvalid : ∀ i, (0 ≤ (x i).fan ∧ (x i).fan ≤ (x i).qty) ∧
      (0 ≤ (y i).fan ∧ (y i).fan ≤ (y i).qty) := by
    intro i
    have hg := hv i
    have hi := hq i (Finset.mem_univ i)
    unfold bal_near at hi
    dsimp only [x, y]
    rcases le_total (g i).fan (q i) with h | h
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right h]
      omega
  refine ⟨x, y, ?_, ?_, hsplit⟩
  · exact bal_good (g := g) (x := x) (fun i => (hvalid i).1) htot hrow
  exact bal_good (g := g) (x := y) (fun i => (hvalid i).2) (bal_compl htot hsize)
    (fun i => bal_compl (hrow i) (hsplit i).1)

/-- Two singleton fans and one row of three rebels rule out −1 with two actions. -/
theorem bal_sharp :
    ∃ g : Game (Fin 3), (∀ i, 0 ≤ (g i).fan ∧ (g i).fan ≤ (g i).qty) ∧
      ¬ ∃ x y : Col (Fin 3), Good g (-1) x ∧ Good g (-1) y ∧
        ∀ i, (x i).qty + (y i).qty = (g i).qty ∧ (x i).fan + (y i).fan = (g i).fan := by
  let g : Game (Fin 3) := fun i => if i.val = 2 then ⟨3, 0⟩ else ⟨1, 1⟩
  refine ⟨g, ?_, ?_⟩
  · intro i
    dsimp only [g]
    split <;> decide
  have hsum (z : Col (Fin 3)) :
      size z = (z 0).qty + ((z 1).qty + (z 2).qty) := by
    have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    unfold size
    rw [hu, Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.sum_singleton]
  have hg : size g = 5 := hsum g
  have hd : deg g 0 = 4 ∧ deg g 1 = 4 ∧ deg g 2 = 2 := by
    change size g - 1 = 4 ∧ size g - 1 = 4 ∧ size g - 3 = 2
    omega
  -- A column containing a fan needs at least three players. Its rebels
  -- then force it to contain at most one fan.
  have bal_bound (z : Col (Fin 3)) (hz : Good g (-1) z)
      (hq : (z 0).qty + (z 1).qty ≤ 2) (hf : (z 2).fan = 0) :
      2 * ((z 0).fan + (z 1).fan) ≤ (z 2).qty := by
    have hu := (hz 0).upper
    have hv := (hz 1).upper
    have hn := (hz 2).nonneg
    by_cases hp : 0 < (z 0).fan + (z 1).fan
    · have hb : 3 ≤ size z := by
        by_cases h : 0 < (z 0).fan
        · have hc := (hz 0).pro h
          rw [hd.1, ext] at hc
          omega
        · have hc := (hz 1).pro (by omega)
          rw [hd.2.1, ext] at hc
          omega
      rw [hsum] at hb
      have hc := (hz 2).con (by omega)
      rw [hd.2.2, ext, hsum] at hc
      omega
    · omega
  rintro ⟨x, y, hx, hy, hs⟩
  have h0 : (x 0).qty + (y 0).qty = 1 ∧ (x 0).fan + (y 0).fan = 1 := hs 0
  have h1 : (x 1).qty + (y 1).qty = 1 ∧ (x 1).fan + (y 1).fan = 1 := hs 1
  have h2 : (x 2).qty + (y 2).qty = 3 ∧ (x 2).fan + (y 2).fan = 0 := hs 2
  have nx := add_nonneg (hx 0).nonneg (hx 1).nonneg
  have ny := add_nonneg (hy 0).nonneg (hy 1).nonneg
  have fx := (hx 2).lower
  have fy := (hy 2).lower
  have hbx := bal_bound x hx (by omega) (by omega)
  have hby := bal_bound y hy (by omega) (by omega)
  omega

end FashionThree
end

#print axioms FashionThree.Cell
#print axioms FashionThree.Game
#print axioms FashionThree.Col
#print axioms FashionThree.size
#print axioms FashionThree.deg
#print axioms FashionThree.ext
#print axioms FashionThree.Allowed
#print axioms FashionThree.Good
#print axioms FashionThree.Active
#print axioms FashionThree.Works
#print axioms FashionThree.Fits
#print axioms FashionThree.Allowed.nonneg
#print axioms FashionThree.ext_le
#print axioms FashionThree.ext_nonneg
#print axioms FashionThree.two_le
#print axioms FashionThree.three_le
#print axioms FashionThree.PairFits
#print axioms FashionThree.bin_ext_add
#print axioms FashionThree.bin_forced
#print axioms FashionThree.bin_allowed
#print axioms FashionThree.bin_split
#print axioms FashionThree.pair_test
#print axioms FashionThree.Feasible
#print axioms FashionThree.pad_empty
#print axioms FashionThree.pad_empty_good
#print axioms FashionThree.pad_cons
#print axioms FashionThree.pad_valid
#print axioms FashionThree.pair_feasible
#print axioms FashionThree.Fits.feasible
#print axioms FashionThree.PairFits.fits
#print axioms FashionThree.bal_near
#print axioms FashionThree.bal_step
#print axioms FashionThree.bal_halves
#print axioms FashionThree.bal_compl
#print axioms FashionThree.bal_good
#print axioms FashionThree.balanced
#print axioms FashionThree.bal_sharp
