import FashionLayout
import Mathlib.Data.Finset.Max

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section
namespace FashionThree
open scoped Classical

variable {I A : Type} [Fintype I]

theorem act_nonneg [Fintype A] {g : Game I} {t : ℤ} {p : A → Col I}
    (hp : Works g t p) (i : I) : 0 ≤ (g i).qty := by
  rw [← hp.total i]
  exact Finset.sum_nonneg fun a _ => (hp.valid a i).nonneg

theorem act_pair [Fintype A] {g : Game I} {t : ℤ} {p : A → Col I}
    (hp : Works g t p) {x y : A} (hxy : x ≠ y) (i : I) :
    (p x i).qty + (p y i).qty ≤ (g i).qty := by
  rw [← hp.total i]
  exact two_le (q := fun a => (p a i).qty) (fun a => (hp.valid a i).nonneg) hxy

/-- A witness contributes at least one vertex in its own part. -/
theorem act_bound {g : Game I} {t : ℤ} {q : Col I} (hq : Good g t q)
    {i : I} (hi : 0 < (q i).fan) : size g - (g i).qty + t + 2 ≤ 2 * size q := by
  have ha := (hq i).pro hi
  have hb := (hq i).upper
  unfold deg ext at ha
  omega

theorem act_fans [Fintype A] {g : Game I} {t : ℤ} {p : A → Col I}
    (hp : Works g t p) (ht : -1 ≤ t)
    (hs : ∀ i a b, 0 < (p a i).fan → 0 < (p b i).fan → a = b)
    {x y : A} (hxy : x ≠ y) {i j : I} (hij : i ≠ j)
    (hi : 0 < (p x i).fan) (hj : 0 < (p y j).fan) (k : I) :
    (p x k).fan + (p y k).fan = (g k).fan := by
  have hm : y ∈ Finset.univ.erase x :=
    Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  have hz : ∑ a ∈ (Finset.univ.erase x).erase y, (p a k).fan = 0 := by
    refine Finset.sum_eq_zero ?_
    intro z hz
    obtain ⟨hzy, hmem⟩ := Finset.mem_erase.mp hz
    have hzx := (Finset.mem_erase.mp hmem).1
    have hl := (hp.valid z k).lower
    by_contra hne
    have hk : 0 < (p z k).fan := by omega
    have hik : i ≠ k := by
      intro e
      subst k
      exact hzx (hs i z x hk hi)
    have hjk : j ≠ k := by
      intro e
      subst k
      exact hzy (hs j z y hk hj)
    have hparts : (g i).qty + (g j).qty + (g k).qty ≤ size g :=
      three_le (q := fun u => (g u).qty) (act_nonneg hp) hij hik hjk
    have hcols : size (p x) + size (p y) + size (p z) ≤ size g := by
      unfold size
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro u _
      rw [← hp.total u]
      exact three_le (q := fun a => (p a u).qty) (fun a => (hp.valid a u).nonneg)
        hxy hzx.symm hzy.symm
    have hx := act_bound (hp.valid x) hi
    have hy := act_bound (hp.valid y) hj
    have hw := act_bound (hp.valid z) hk
    omega
  rw [← hp.fans k,
      ← Finset.add_sum_erase Finset.univ (fun a => (p a k).fan) (Finset.mem_univ x),
      ← Finset.add_sum_erase (Finset.univ.erase x) (fun a => (p a k).fan) hm,
      hz, add_zero]

/-- The two witnessed colors cover enough of the neighbors of every part. -/
theorem act_cover [Fintype A] {g : Game I} {t : ℤ} {p : A → Col I}
    (hp : Works g t p) (ht : -1 ≤ t) {x y : A} (hxy : x ≠ y)
    {i j : I} (hij : i ≠ j) (hi : 0 < (p x i).fan) (hj : 0 < (p y j).fan)
    (k : I) : deg g k + t ≤ 2 * (ext (p x) k + ext (p y) k) := by
  by_cases hik : i = k
  · subst k
    have hx := (hp.valid x i).pro hi
    have hy := ext_nonneg (x := p y) (fun u => (hp.valid y u).nonneg) i
    omega
  by_cases hjk : j = k
  · subst k
    have hy := (hp.valid y j).pro hj
    have hx := ext_nonneg (x := p x) (fun u => (hp.valid x u).nonneg) j
    omega
  have hparts : (g i).qty + (g j).qty + (g k).qty ≤ size g :=
    three_le (q := fun u => (g u).qty) (act_nonneg hp) hij hik hjk
  have hx := act_bound (hp.valid x) hi
  have hy := act_bound (hp.valid y) hj
  have hk := act_pair hp hxy k
  unfold deg ext
  omega

/-- Keep the two active columns and combine all remaining vertices as rebels. -/
theorem separate [Fintype A] {g : Game I} {t : ℤ} {p : A → Col I}
    (hp : Works g t p) (ht : -1 ≤ t)
    (hs : ∀ i a b, 0 < (p a i).fan → 0 < (p b i).fan → a = b)
    {x y : A} (hxy : x ≠ y) (hx : Active (p x)) (hy : Active (p y)) : Fits g t := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  have hij : i ≠ j := by
    intro e
    subst j
    exact hxy (hs i x y hi hj)
  let z : Col I := fun k => ⟨(g k).qty - (p x k).qty - (p y k).qty, 0⟩
  refine ⟨p x, p y, z, hp.valid x, hp.valid y, ?_, ?_⟩
  · intro k
    refine ⟨le_rfl, ?_, ?_, ?_⟩
    · change 0 ≤ (g k).qty - (p x k).qty - (p y k).qty
      have hk := act_pair hp hxy k
      omega
    · intro hk
      exact False.elim ((lt_irrefl (0 : ℤ)) hk)
    · intro _
      have he : ext z k = deg g k - ext (p x) k - ext (p y) k := by
        unfold ext deg size
        dsimp only [z]
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        omega
      have hc := act_cover hp ht hxy hij hi hj k
      omega
  · intro k
    dsimp only [z]
    refine ⟨by omega, ?_⟩
    rw [add_zero]
    exact act_fans hp ht hs hxy hij hi hj k

end FashionThree
end

noncomputable section
namespace FashionThree
open scoped Classical

variable {I A : Type} [Fintype I]

def caps_inc (x : Col I) (a : I) : Col I :=
  fun i => ⟨(x i).qty + (if i = a then 1 else 0), (x i).fan⟩

theorem caps_size (x : Col I) (a : I) :
    size (caps_inc x a) = size x + 1 := by
  unfold size
  dsimp only [caps_inc]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hi
    exact ite_eq_right hi
  · intro hn
    exact (hn (Finset.mem_univ a)).elim

theorem caps_self (x : Col I) (a : I) :
    ext (caps_inc x a) a = ext x a := by
  unfold ext
  rw [caps_size]
  change size x + 1 - ((x a).qty + (if a = a then 1 else 0)) = size x - (x a).qty
  rw [ite_eq_left rfl]
  omega

/-- Only a rebel in a different part can obstruct an increment. -/
theorem caps_block {g : Game I} {t : ℤ} {x : Col I} {a : I}
    (ht : t = -1) (hx : Good g t x) (hc : 2 * ext x a ≤ deg g a - t)
    (hbad : ¬ Good g t (caps_inc x a)) :
    ∃ i, i ≠ a ∧ deg g i ≤ 2 * ext x i := by
  by_contra hn
  apply hbad
  intro i
  have h := hx i
  by_cases hi : i = a
  · subst i
    rw [caps_self]
    refine ⟨h.lower, ?_, h.pro, fun _ => hc⟩
    have hu := h.upper
    simp [caps_inc]
    omega
  · have he : ext (caps_inc x a) i = ext x i + 1 := by
      unfold ext
      rw [caps_size]
      simp only [caps_inc, ite_eq_right hi, add_zero]
      omega
    have hr : caps_inc x a i = x i := by simp [caps_inc, hi]
    rw [he, hr]
    refine ⟨h.lower, h.upper, ?_, ?_⟩
    · intro hf
      have := h.pro hf
      omega
    · intro _
      have hlo : 2 * ext x i < deg g i :=
        lt_of_not_ge fun hge => hn ⟨i, hi, hge⟩
      omega

/-- A missing unit rules out two blockers in one part, and the total
degree of three distinct parts rules out three different blockers. -/
theorem caps_possible {g : Game I} {t : ℤ} {x y z : Col I} {a : I}
    (ht : t = -1) (hx : Good g t x) (hy : Good g t y) (hz : Good g t z)
    (hr : ∀ i, (x i).qty + (y i).qty + (z i).qty ≤ (g i).qty)
    (hout : ∀ i, i ≠ a → (x i).qty + (y i).qty + (z i).qty = (g i).qty)
    (hc : 2 * ext x a ≤ deg g a - t ∧ 2 * ext y a ≤ deg g a - t ∧
      2 * ext z a ≤ deg g a - t)
    (hlt : (x a).qty + (y a).qty + (z a).qty < (g a).qty) :
    Good g t (caps_inc x a) ∨ Good g t (caps_inc y a) ∨ Good g t (caps_inc z a) := by
  by_cases ix : Good g t (caps_inc x a)
  · exact Or.inl ix
  by_cases iy : Good g t (caps_inc y a)
  · exact Or.inr (Or.inl iy)
  right
  right
  by_contra iz
  obtain ⟨b, hba, hb⟩ := caps_block ht hx hc.1 ix
  obtain ⟨c, hca, hc'⟩ := caps_block ht hy hc.2.1 iy
  obtain ⟨d, _, hd⟩ := caps_block ht hz hc.2.2 iz
  have px : ∀ i, 0 ≤ (x i).qty := fun i => (hx i).nonneg
  have py : ∀ i, 0 ≤ (y i).qty := fun i => (hy i).nonneg
  have pz : ∀ i, 0 ≤ (z i).qty := fun i => (hz i).nonneg
  have pg : ∀ i, 0 ≤ (g i).qty := fun i =>
    (add_nonneg (add_nonneg (px i) (py i)) (pz i)).trans (hr i)
  have hs : size x + size y + size z < size g := by
    unfold size
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun i _ => hr i) ⟨a, Finset.mem_univ a, hlt⟩
  have he : ∀ i, i ≠ a → ext x i + ext y i + ext z i < deg g i := by
    intro i hi
    have := hout i hi
    unfold ext deg
    omega
  have hbc : b ≠ c := by
    intro h
    subst c
    have he' := he b hba
    have hp := ext_nonneg (x := z) pz b
    omega
  have hbd : b ≠ d := by
    intro h
    subst d
    have he' := he b hba
    have hp := ext_nonneg (x := y) py b
    omega
  have hcd : c ≠ d := by
    intro h
    subst d
    have he' := he c hca
    have hp := ext_nonneg (x := x) px c
    omega
  have hthree : (g b).qty + (g c).qty + (g d).qty ≤ size g :=
    three_le (q := fun i => (g i).qty) pg hbc hbd hcd
  have hxb := px b
  have hyc := py c
  have hzd := pz d
  unfold ext deg at hb hc' hd
  omega

/-- Complete the deficient part by adding rebels one at a time. -/
theorem fill_part {g : Game I} {t : ℤ} {x y z : Col I} {a : I}
    (ht : t = -1) (hx : Good g t x) (hy : Good g t y) (hz : Good g t z)
    (hr : ∀ i, (x i).qty + (y i).qty + (z i).qty ≤ (g i).qty)
    (hout : ∀ i, i ≠ a → (x i).qty + (y i).qty + (z i).qty = (g i).qty)
    (hf : ∀ i, (x i).fan + (y i).fan + (z i).fan = (g i).fan)
    (hc : 2 * ext x a ≤ deg g a - t ∧ 2 * ext y a ≤ deg g a - t ∧
      2 * ext z a ≤ deg g a - t) : Fits g t := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (x a).qty + (y a).qty + (z a).qty + (n : ℤ) = (g a).qty := by
    refine ⟨((g a).qty - ((x a).qty + (y a).qty + (z a).qty)).toNat, ?_⟩
    have := hr a
    omega
  induction n generalizing x y z with
  | zero =>
    refine ⟨x, y, z, hx, hy, hz, ?_⟩
    intro i
    refine ⟨?_, hf i⟩
    by_cases hi : i = a
    · subst i
      omega
    · exact hout i hi
  | succ n ih =>
    have hlt : (x a).qty + (y a).qty + (z a).qty < (g a).qty := by omega
    have step (u v w : Col I) (hu : Good g t u) (hv : Good g t v) (hw : Good g t w)
        (hq : ∀ i, (u i).qty + (v i).qty + (w i).qty =
          (x i).qty + (y i).qty + (z i).qty + (if i = a then 1 else 0))
        (hfan : ∀ i, (u i).fan + (v i).fan + (w i).fan = (g i).fan)
        (hcap : 2 * ext u a ≤ deg g a - t ∧ 2 * ext v a ≤ deg g a - t ∧
          2 * ext w a ≤ deg g a - t) : Fits g t := by
      refine ih (x := u) (y := v) (z := w) hu hv hw ?_ ?_ hfan hcap ?_
      · intro i
        rw [hq i]
        by_cases hi : i = a
        · subst i
          rw [ite_eq_left rfl]
          omega
        · rw [ite_eq_right hi, add_zero]
          exact hr i
      · intro i hi
        rw [hq i, ite_eq_right hi, add_zero]
        exact hout i hi
      · rw [hq a, ite_eq_left rfl]
        omega
    rcases caps_possible ht hx hy hz hr hout hc hlt with hi | hi | hi
    · refine step (caps_inc x a) y z hi hy hz ?_ hf ?_
      · intro i
        simp only [caps_inc]
        omega
      · rw [caps_self]
        exact hc
    · refine step x (caps_inc y a) z hx hi hz ?_ hf ?_
      · intro i
        simp only [caps_inc]
        omega
      · rw [caps_self]
        exact hc
    · refine step x y (caps_inc z a) hx hy hi ?_ hf ?_
      · intro i
        simp only [caps_inc]
        omega
      · rw [caps_self]
        exact hc

end FashionThree
end

noncomputable section
namespace FashionThree
open scoped Classical
variable {I A : Type} [Fintype I] [Fintype A]
variable {g : Game I} {t : ℤ} {p : A → Col I}

theorem Works.ext_total (hp : Works g t p) (i : I) :
    ∑ u, ext (p u) i = deg g i := by
  unfold ext deg size
  rw [Finset.sum_sub_distrib, Finset.sum_comm, hp.total i]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => hp.total j)

theorem Works.empty_away (hp : Works g t p) (a : I) (hd : 2 ≤ deg g a) (ht : -1 ≤ t)
    {u : A} (hu : ext (p u) a ≤ 0) (i : I) :
    (p u i).fan = 0 ∧ (i ≠ a → (p u i).qty = 0) := by
  have hh := hp.valid u i
  have hn := hh.lower
  by_cases hi : i = a
  · subst i
    refine ⟨?_, fun h => (h rfl).elim⟩
    have := hh.pro
    omega
  · have hb := two_le (q := fun j => (p u j).qty)
      (fun j => (hp.valid u j).nonneg) hi
    change (p u i).qty + (p u a).qty ≤ size (p u) at hb
    have hupp := hh.upper
    unfold ext at hu
    exact ⟨by omega, fun _ => by omega⟩

/-- With two fans in one part on distinct actions, at most one further
vertex outside that part can have a third action. -/
theorem repeated (hp : Works g t p) (ht : -1 ≤ t) {a : I} (hd : 2 ≤ deg g a)
    {x y : A} (hne : x ≠ y) (hx : 0 < (p x a).fan) (hy : 0 < (p y a).fan) :
    Fits g t := by
  have hx' := (hp.valid x a).pro hx
  have hy' := (hp.valid y a).pro hy
  have hq (i : I) (u : A) := (hp.valid u i).nonneg
  have he (u : A) := ext_nonneg (x := p u) (fun i => hq i u) a
  have hm : y ∈ Finset.univ.erase x :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  let s := (Finset.univ.erase x).erase y
  have hout : ext (p x) a + (ext (p y) a + ∑ u ∈ s, ext (p u) a) = deg g a := by
    rw [← hp.ext_total a, ← Finset.add_sum_erase Finset.univ
      (fun u => ext (p u) a) (Finset.mem_univ x),
      ← Finset.add_sum_erase (Finset.univ.erase x) (fun u => ext (p u) a) hm]
  have hsum (f : A → ℤ) : f x + (f y + ∑ u ∈ s, f u) = ∑ u, f u := by
    unfold s
    rw [Finset.add_sum_erase _ _ hm, Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  by_cases hz : ∃ z ∈ s, 0 < ext (p z) a
  · obtain ⟨z, hzs, hz⟩ := hz
    have hsmall : ∑ u ∈ s.erase z, ext (p u) a = 0 := by
      rw [← Finset.add_sum_erase s (fun u => ext (p u) a) hzs] at hout
      have h0 : 0 ≤ ∑ u ∈ s.erase z, ext (p u) a :=
        Finset.sum_nonneg (fun u _ => he u)
      omega
    have hev (u : A) (hu : u ∈ s.erase z) : ext (p u) a ≤ 0 :=
      (Finset.single_le_sum (f := fun v => ext (p v) a) (fun v _ => he v) hu).trans hsmall.le
    have hsum' (f : A → ℤ) :
        f x + (f y + (f z + ∑ u ∈ s.erase z, f u)) = ∑ u, f u := by
      rw [Finset.add_sum_erase _ _ hzs, hsum]
    have htotal (i : I) :
        (p x i).qty + ((p y i).qty + ((p z i).qty + ∑ u ∈ s.erase z, (p u i).qty)) =
          (g i).qty := (hsum' (fun u => (p u i).qty)).trans (hp.total i)
    rw [← Finset.add_sum_erase s (fun u => ext (p u) a) hzs, hsmall] at hout
    refine fill_part (a := a) (by omega) (hp.valid x) (hp.valid y) (hp.valid z) ?_ ?_ ?_ ?_
    · intro i
      have hi := htotal i
      have hn : 0 ≤ ∑ u ∈ s.erase z, (p u i).qty :=
        Finset.sum_nonneg (fun u _ => hq i u)
      omega
    · intro i hi
      have h := htotal i
      have hzero : ∑ u ∈ s.erase z, (p u i).qty = 0 :=
        Finset.sum_eq_zero (fun u hu => (hp.empty_away a hd ht (hev u hu) i).2 hi)
      omega
    · intro i
      have h := (hsum' (fun u => (p u i).fan)).trans (hp.fans i)
      have hzero : ∑ u ∈ s.erase z, (p u i).fan = 0 :=
        Finset.sum_eq_zero (fun u hu => (hp.empty_away a hd ht (hev u hu) i).1)
      omega
    · omega
  · have hzero (u : A) (hu : u ∈ s) : ext (p u) a ≤ 0 :=
      le_of_not_gt (fun h => hz ⟨u, hu, h⟩)
    let r : Col I := fun i => ⟨∑ u ∈ s, (p u i).qty, 0⟩
    have hempty (i : I) (hi : i ≠ a) : (r i).qty = 0 :=
      Finset.sum_eq_zero (fun u hu => (hp.empty_away a hd ht (hzero u hu) i).2 hi)
    have hs : size r = (r a).qty := by
      exact Finset.sum_eq_single_of_mem a (Finset.mem_univ a) (fun i _ hi => hempty i hi)
    refine ⟨p x, p y, r, hp.valid x, hp.valid y, ?_, ?_⟩
    · intro i
      refine ⟨le_rfl, Finset.sum_nonneg (fun u _ => hq i u), fun h => (lt_irrefl (0 : ℤ) h).elim, ?_⟩
      intro h
      change 0 < (r i).qty at h
      have hi : i = a := by
        by_contra hne'
        rw [hempty i hne'] at h
        omega
      subst i
      have hn : 0 ≤ ∑ u ∈ s, ext (p u) a := Finset.sum_nonneg (fun u _ => he u)
      rw [ext, hs]
      omega
    · intro i
      have hf : ∑ u ∈ s, (p u i).fan = 0 :=
        Finset.sum_eq_zero (fun u hu => (hp.empty_away a hd ht (hzero u hu) i).1)
      constructor
      · rw [add_assoc]
        exact (hsum (fun u => (p u i).qty)).trans (hp.total i)
      · have h := (hsum (fun u => (p u i).fan)).trans (hp.fans i)
        change (p x i).fan + (p y i).fan + 0 = (g i).fan
        omega

end FashionThree
end

noncomputable section
namespace FashionThree
open scoped Classical

variable {I A : Type} [Fintype I]

def split_col (w : I → ℤ) (c : I → Bool) (b : Bool) : Col I :=
  fun i => ⟨if c i = b then w i else 0, 0⟩

def split_cost (w : I → ℤ) (c : I → Bool) : ℕ :=
  (size (split_col w c true) - size (split_col w c false)).natAbs

omit [Fintype I] in
theorem split_add (w : I → ℤ) (c : I → Bool) (b : Bool) (i : I) :
    (split_col w c b i).qty + (split_col w c (!b) i).qty = w i := by
  simp only [split_col]
  cases b <;> cases c i <;> simp

/-- Flipping one part leaves both outside counts unchanged there. -/
theorem split_outside (w : I → ℤ) (c d : I → Bool) (i : I)
    (hoff : ∀ j, j ≠ i → d j = c j) (b : Bool) :
    ext (split_col w d b) i = ext (split_col w c b) i := by
  have he : ∑ j ∈ Finset.univ.erase i, (split_col w d b j).qty =
      ∑ j ∈ Finset.univ.erase i, (split_col w c b j).qty := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    simp only [split_col, hoff j (Finset.mem_erase.mp hj).1]
  unfold ext size
  rw [← Finset.add_sum_erase Finset.univ (fun j => (split_col w d b j).qty) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j => (split_col w c b j).qty) (Finset.mem_univ i), he]
  omega

/-- An occupied part cannot have more outside weight on its own side. -/
theorem split_local (w : I → ℤ) (c : I → Bool)
    (hmin : ∀ d, split_cost w c ≤ split_cost w d) (b : Bool) (i : I)
    (hi : 0 < (split_col w c b i).qty) :
    ext (split_col w c b) i ≤ ext (split_col w c (!b)) i := by
  have hc : c i = b := by
    by_contra hn
    simp [split_col, hn] at hi
  let d : I → Bool := fun j => if j = i then !b else c j
  have hd : d i = !b := by simp [d]
  have hoff (j : I) (hj : j ≠ i) : d j = c j := by simp [d, hj]
  have he := split_outside w c d i hoff true
  have hf := split_outside w c d i hoff false
  have hm := hmin d
  have hbefore (a : Bool) : (split_col w c a i).qty = if b = a then w i else 0 := by
    simp only [split_col, hc]
  have hafter (a : Bool) : (split_col w d a i).qty = if (!b) = a then w i else 0 := by
    simp only [split_col, hd]
  unfold split_cost at hm
  unfold ext at he hf ⊢
  simp only [hbefore, hafter] at hi he hf ⊢
  cases b <;> simp at hi he hf ⊢ <;> omega

theorem split_good {g : Game I} {t : ℤ} (w : I → ℤ) (c : I → Bool)
    (hw : ∀ i, 0 ≤ w i) (hle : ∀ i, 0 < w i → (∑ j, w j) - w i ≤ deg g i - t)
    (hmin : ∀ d, split_cost w c ≤ split_cost w d) (b : Bool) :
    Good g t (split_col w c b) := by
  intro i
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · change 0 ≤ if c i = b then w i else 0
    split
    · exact hw i
    · exact le_rfl
  · intro h
    exact (lt_irrefl (0 : ℤ) h).elim
  · intro h
    have hbal := split_local w c hmin b i h
    let r : Col I := fun j => ⟨(split_col w c b j).qty + (split_col w c (!b) j).qty, 0⟩
    have hpos : 0 < w i := by
      change 0 < (if c i = b then w i else 0) at h
      split at h
      · exact h
      · omega
    have hr := hle i hpos
    have hsum : (∑ j, w j) = size r := by
      exact Finset.sum_congr rfl fun j _ => (split_add w c b j).symm
    rw [hsum, ← split_add w c b i] at hr
    have hs : size r = size (split_col w c b) + size (split_col w c (!b)) := by
      unfold size
      exact Finset.sum_add_distrib
    unfold ext at hbal ⊢
    rw [hs] at hr
    omega

/-- Put all remaining rebels in each part on one of two new actions. -/
theorem split_rest_of {g : Game I} {x : Col I} {t : ℤ}
    (hx : Good g t x) (hfan : ∀ i, (x i).fan = (g i).fan)
    (hqty : ∀ i, (x i).qty ≤ (g i).qty) (ht : ∀ i, (x i).qty < (g i).qty → t ≤ ext x i) : Fits g t := by
  let w : I → ℤ := fun i => (g i).qty - (x i).qty
  have hw (i : I) : 0 ≤ w i := sub_nonneg.mpr (hqty i)
  have hle (i : I) (h : 0 < w i) : (∑ j, w j) - w i ≤ deg g i - t := by
    have he := ht i (sub_pos.mp h)
    unfold ext deg size at *
    dsimp only [w]
    rw [Finset.sum_sub_distrib]
    omega
  obtain ⟨c, _, hc⟩ := Finset.exists_min_image Finset.univ (split_cost w)
    ⟨fun _ => false, Finset.mem_univ _⟩
  have hmin (d : I → Bool) : split_cost w c ≤ split_cost w d := hc d (Finset.mem_univ d)
  refine ⟨x, split_col w c true, split_col w c false, hx,
    split_good w c hw hle hmin true, split_good w c hw hle hmin false, ?_⟩
  intro i
  constructor
  · have hs : (split_col w c true i).qty + (split_col w c false i).qty =
        (g i).qty - (x i).qty := split_add w c true i
    omega
  · change (x i).fan + 0 + 0 = (g i).fan
    rw [add_zero, add_zero, hfan i]

theorem split_rest {g : Game I} {x : Col I} {t : ℤ}
    (hx : Good g t x) (hfan : ∀ i, (x i).fan = (g i).fan)
    (hqty : ∀ i, (x i).qty ≤ (g i).qty) (ht : t ≤ 0) : Fits g t :=
  split_rest_of hx hfan hqty (fun i _ => ht.trans (ext_nonneg (x := x) (fun j => (hx j).nonneg) i))

end FashionThree
end

#print axioms FashionThree.act_nonneg
#print axioms FashionThree.act_pair
#print axioms FashionThree.act_bound
#print axioms FashionThree.act_fans
#print axioms FashionThree.act_cover
#print axioms FashionThree.separate
#print axioms FashionThree.caps_inc
#print axioms FashionThree.caps_size
#print axioms FashionThree.caps_self
#print axioms FashionThree.caps_block
#print axioms FashionThree.caps_possible
#print axioms FashionThree.fill_part
#print axioms FashionThree.Works.ext_total
#print axioms FashionThree.Works.empty_away
#print axioms FashionThree.repeated
#print axioms FashionThree.split_col
#print axioms FashionThree.split_cost
#print axioms FashionThree.split_add
#print axioms FashionThree.split_outside
#print axioms FashionThree.split_local
#print axioms FashionThree.split_good
#print axioms FashionThree.split_rest_of
#print axioms FashionThree.split_rest
