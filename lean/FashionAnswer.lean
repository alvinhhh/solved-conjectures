import FashionOne
import FashionFlow
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Find

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section
namespace FashionThree
open scoped Classical

def fiber {V A : Type} [Fintype V] (f : V → A) (a : A) : ℤ :=
  (Fintype.card {v // f v = a} : ℤ)

theorem fiber_sum {V A : Type} [Fintype V] [Fintype A] (f : V → A) :
    ∑ a, fiber f a = (Fintype.card V : ℤ) := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma] at h
  unfold fiber
  rw [← Nat.cast_sum, h]

theorem color_count (V : Type) [Fintype V] {A : Type} [Fintype A] (n : A → ℤ)
    (hn : ∀ a, 0 ≤ n a) (hs : ∑ a, n a = (Fintype.card V : ℤ)) :
    ∃ f : V → A, ∀ a, fiber f a = n a := by
  have hcard : (Fintype.card (Σ a, Fin (n a).toNat) : ℤ) = (Fintype.card V : ℤ) := by
    rw [Fintype.card_sigma, Nat.cast_sum, ← hs]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [Fintype.card_fin, Int.toNat_of_nonneg (hn a)]
  let e : V ≃ (Σ a, Fin (n a).toNat) :=
    Fintype.equivOfCardEq (Int.ofNat_injective hcard.symm)
  refine ⟨fun v => (e v).1, fun a => ?_⟩
  let d : {v : V // (e v).1 = a} ≃ Fin (n a).toNat :=
    (e.subtypeEquivOfSubtype (p := fun s => s.1 = a)).trans
      (Equiv.sigmaSubtype (β := fun b => Fin (n b).toNat) a)
  unfold fiber
  rw [Fintype.card_congr d, Fintype.card_fin, Int.toNat_of_nonneg (hn a)]

end FashionThree
end

noncomputable section
namespace FashionThree
open scoped Classical

variable {I A : Type} [Fintype I]

/-- Each player chooses a color and earns at least the threshold against the other parts. -/
def Playable (g : Game I) (t : ℤ) (k : ℕ) : Prop :=
  ∃ (f : (i : I) → Fin (g i).fan.toNat → Fin k)
    (r : (i : I) → Fin ((g i).qty - (g i).fan).toNat → Fin k),
    (∀ i v, t ≤ 2 * (∑ j ∈ Finset.univ.erase i,
      (fiber (f j) (f i v) + fiber (r j) (f i v))) - deg g i) ∧
    (∀ i v, t ≤ deg g i - 2 * (∑ j ∈ Finset.univ.erase i,
      (fiber (f j) (r i v) + fiber (r j) (r i v))))

theorem play_nonneg {V : Type} [Fintype V] (u : V → A) (a : A) :
    0 ≤ fiber u a := by
  unfold fiber
  omega

theorem play_pos {V : Type} [Fintype V] (u : V → A) (a : A) :
    0 < fiber u a ↔ ∃ v, u v = a := by
  have hc : 0 < fiber u a ↔ 0 < Fintype.card {v // u v = a} := by
    unfold fiber
    constructor <;> intro h <;> omega
  rw [hc, Fintype.card_pos_iff]
  constructor
  · rintro ⟨v⟩
    exact ⟨v.val, v.property⟩
  · rintro ⟨v, hv⟩
    exact ⟨⟨v, hv⟩⟩

theorem play_ext (x : Col I) (i : I) :
    ext x i = ∑ j ∈ Finset.univ.erase i, (x j).qty := by
  unfold ext size
  rw [← Finset.add_sum_erase Finset.univ (fun j => (x j).qty) (Finset.mem_univ i)]
  omega

theorem playable_iff {g : Game I} {t : ℤ} {k : ℕ}
    (hv : ∀ i, 0 ≤ (g i).fan ∧ (g i).fan ≤ (g i).qty) :
    Playable g t k ↔ Feasible g t k := by
  constructor
  · rintro ⟨f, r, hf, hr⟩
    let p : Fin k → Col I := fun a i =>
      ⟨fiber (f i) a + fiber (r i) a, fiber (f i) a⟩
    refine ⟨p, ?_, ?_, ?_⟩
    · intro i
      change ∑ a, (fiber (f i) a + fiber (r i) a) = (g i).qty
      rw [Finset.sum_add_distrib, fiber_sum (f i), fiber_sum (r i),
        Fintype.card_fin, Fintype.card_fin, Int.toNat_of_nonneg (hv i).1,
        Int.toNat_of_nonneg (sub_nonneg.mpr (hv i).2)]
      omega
    · intro i
      change ∑ a, fiber (f i) a = (g i).fan
      rw [fiber_sum, Fintype.card_fin, Int.toNat_of_nonneg (hv i).1]
    · intro a i
      have he : ext (p a) i = ∑ j ∈ Finset.univ.erase i,
          (fiber (f j) a + fiber (r j) a) := play_ext (p a) i
      refine ⟨play_nonneg (f i) a, le_add_of_nonneg_right (play_nonneg (r i) a), ?_, ?_⟩
      · intro h
        obtain ⟨v, ha⟩ := (play_pos (f i) a).mp h
        have ht := hf i v
        rw [ha, ← he] at ht
        omega
      · intro h
        change fiber (f i) a < fiber (f i) a + fiber (r i) a at h
        obtain ⟨v, ha⟩ := (play_pos (r i) a).mp (by omega)
        have ht := hr i v
        rw [ha, ← he] at ht
        omega
  · rintro ⟨p, hp⟩
    have hF : ∀ i, ∃ f : Fin (g i).fan.toNat → Fin k,
        ∀ a, fiber f a = (p a i).fan := by
      intro i
      refine color_count (Fin (g i).fan.toNat) (fun a => (p a i).fan)
        (fun a => (hp.valid a i).lower) ?_
      rw [hp.fans i, Fintype.card_fin, Int.toNat_of_nonneg (hv i).1]
    have hR : ∀ i, ∃ r : Fin ((g i).qty - (g i).fan).toNat → Fin k,
        ∀ a, fiber r a = (p a i).qty - (p a i).fan := by
      intro i
      refine color_count (Fin ((g i).qty - (g i).fan).toNat)
        (fun a => (p a i).qty - (p a i).fan)
        (fun a => sub_nonneg.mpr (hp.valid a i).upper) ?_
      rw [Finset.sum_sub_distrib, hp.total i, hp.fans i, Fintype.card_fin,
        Int.toNat_of_nonneg (sub_nonneg.mpr (hv i).2)]
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice hF
    obtain ⟨r, hr⟩ := Classical.axiomOfChoice hR
    have he (i : I) (a : Fin k) :
        (∑ j ∈ Finset.univ.erase i, (fiber (f j) a + fiber (r j) a)) = ext (p a) i := by
      rw [play_ext]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [hf j a, hr j a]
      omega
    refine ⟨f, r, ?_, ?_⟩
    · intro i v
      rw [he]
      have h := (play_pos (f i) (f i v)).mpr ⟨v, rfl⟩
      rw [hf i (f i v)] at h
      have ht := (hp.valid (f i v) i).pro h
      omega
    · intro i v
      rw [he]
      have h := (play_pos (r i) (r i v)).mpr ⟨v, rfl⟩
      rw [hr i (r i v)] at h
      have ht := (hp.valid (r i v) i).con (by omega)
      omega

end FashionThree
end

noncomputable section
namespace FashionThree
open scoped Classical

variable {I A : Type} [Fintype I] {g : Game I} {t u : ℤ} {k : ℕ}

/-- Nonempty parts, at least two vertices outside each part, and valid types. -/
structure Regular (g : Game I) : Prop where
  pos : ∀ i, 0 < (g i).qty
  degree : ∀ i, 2 ≤ deg g i
  types : ∀ i, 0 ≤ (g i).fan ∧ (g i).fan ≤ (g i).qty

theorem Feasible.lower (h : Feasible g t k) (hu : u ≤ t) : Feasible g u k := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, hp.total, hp.fans, ?_⟩
  intro a i
  have hs := hp.valid a i
  refine ⟨hs.lower, hs.upper, ?_, ?_⟩
  · intro h'
    have := hs.pro h'
    omega
  · intro h'
    have := hs.con h'
    omega

theorem baseline (hg : Regular g) (hk : 2 ≤ k) : Feasible g (-2) k := by
  have h : PairFits g (-2) := balanced hg.types
  rcases eq_or_lt_of_le hk with h2 | h3
  · subst k
    exact pair_feasible.mpr h
  · exact h.fits.feasible h3

theorem Works.sub [Fintype A] {p : A → Col I} (hp : Works g t p) (x : A) (i : I) :
    (p x i).qty ≤ (g i).qty := by
  rw [← hp.total i]
  exact Finset.single_le_sum (f := fun a => (p a i).qty)
    (fun a _ => (hp.valid a i).nonneg) (Finset.mem_univ x)

theorem Works.degree [Fintype A] {p : A → Col I} (hp : Works g t p) (hg : Regular g)
    (i : I) : t ≤ deg g i := by
  have he : ∃ x, 0 < (p x i).qty := by
    by_contra h
    have hs : ∑ x, (p x i).qty ≤ 0 := Finset.sum_nonpos
      (fun x _ => le_of_not_gt (fun hx => h ⟨x, hx⟩))
    rw [hp.total i] at hs
    exact (not_lt_of_ge hs) (hg.pos i)
  obtain ⟨x, hx⟩ := he
  have h := hp.valid x i
  by_cases hf : 0 < (p x i).fan
  · have h1 := h.pro hf
    have h2 : ext (p x) i ≤ deg g i := ext_le (x := p x) (y := g) (hp.sub x) i
    omega
  · have h1 := h.con (by omega)
    have h2 := ext_nonneg (x := p x) (fun j => (hp.valid x j).nonneg) i
    omega

/-- One active action, or none at a nonpositive threshold. -/
theorem Works.single [Fintype A] {p : A → Col I} (hp : Works g t p) (hg : Regular g)
    (hc : t ≤ 0 ∨ Active g) {x : A} (hs : ∀ y, Active (p y) → y = x) :
    Fits g t := by
  have hf (i : I) : (p x i).fan = (g i).fan := by
    rw [← hp.fans i]
    symm
    refine Finset.sum_eq_single_of_mem x (Finset.mem_univ x) ?_
    intro y _ hn
    have h0 := (hp.valid y i).lower
    have hh : ¬ 0 < (p y i).fan := fun h => hn (hs y ⟨i, h⟩)
    omega
  by_cases ht : t ≤ 0
  · exact split_rest (hp.valid x) hf (hp.sub x) ht
  · obtain ⟨i, hi⟩ := hc.resolve_left ht
    exact positive_one (hp.valid x) hf (hp.sub x) (hp.degree hg)
      (lt_of_not_ge ht) ⟨i, by rw [hf i]; exact hi⟩

/-- Three actions suffice at every threshold at least −1 with a fan, and
at both nonpositive thresholds −1 and 0 regardless of types. -/
theorem compress [Fintype A] [Nonempty A] {p : A → Col I}
    (hg : Regular g) (ht : -1 ≤ t) (hc : t ≤ 0 ∨ Active g) (hp : Works g t p) :
    Fits g t := by
  by_cases h : ∃ (i : I) (x y : A), x ≠ y ∧ 0 < (p x i).fan ∧ 0 < (p y i).fan
  · obtain ⟨i, x, y, hxy, hx, hy⟩ := h
    exact repeated hp ht (hg.degree i) hxy hx hy
  have hs (i : I) (x y : A) (hx : 0 < (p x i).fan) (hy : 0 < (p y i).fan) : x = y :=
    Classical.byContradiction (fun hn => h ⟨i, x, y, hn, hx, hy⟩)
  by_cases hr : ∃ x, Active (p x)
  · obtain ⟨x, hx⟩ := hr
    by_cases hy : ∃ y, x ≠ y ∧ Active (p y)
    · obtain ⟨y, hxy, hy⟩ := hy
      exact separate hp ht hs hxy hx hy
    · exact hp.single hg hc (x := x)
        (fun y ha => Classical.byContradiction (fun hn => hy ⟨y, Ne.symm hn, ha⟩))
  · exact hp.single hg hc (x := Classical.arbitrary A) (fun y ha => (hr ⟨y, ha⟩).elim)

theorem three_iff (hg : Regular g) (hk : 3 ≤ k) (hc : t ≤ 0 ∨ Active g) :
    Feasible g t k ↔ Fits g t := by
  refine ⟨?_, fun h => h.feasible hk⟩
  intro h
  by_cases ht : -1 ≤ t
  · have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    obtain ⟨p, hp⟩ := h
    exact compress hg ht hc hp
  · have h2 := (baseline hg (le_refl 2)).lower (u := t) (by omega)
    exact (pair_feasible.mp h2).fits

theorem color_bound (hg : Regular g) (hk : 2 ≤ k) (hc : t ≤ 0 ∨ Active g) :
    Feasible g t k ↔ Feasible g t (min k 3) := by
  by_cases h : 3 ≤ k
  · rw [min_eq_right h, three_iff hg h hc, three_iff hg (le_refl 3) hc]
  · rw [min_eq_left (by omega : k ≤ 3)]

/-- A test at zero and minus one that never enumerates profiles with more than three actions. -/
def Test (g : Game I) (t : ℤ) (k : ℕ) : Prop :=
  if k = 2 then
    ∃ v : I → ℤ, ∀ i, 0 ≤ v i ∧ v i ≤ (g i).qty ∧
      (let d := 2 * ((∑ j, v j) - v i) - deg g i;
       (t ≤ d ∧ d ≤ -t) ∨
       (v i = (g i).fan ∧ t ≤ d) ∨
       (v i = (g i).qty - (g i).fan ∧ d ≤ -t))
  else IntervalTest g t

theorem test_iff (hg : Regular g) (hk : 2 ≤ k) (ht : t ≤ 0) :
    Test g t k ↔ Feasible g t k := by
  unfold Test
  split
  · subst k
    exact (pair_test hg.types (.inl ht)).symm.trans pair_feasible.symm
  · exact interval_iff.trans (three_iff hg (by omega : 3 ≤ k) (.inl ht)).symm

def Optimum (g : Game I) (k : ℕ) (t : ℤ) : Prop :=
  Feasible g t k ∧ ∀ u : ℤ, Feasible g u k → u ≤ t

theorem optimum_step : Optimum g k t ↔ Feasible g t k ∧ ¬ Feasible g (t + 1) k := by
  constructor
  · rintro ⟨h, hmax⟩
    refine ⟨h, ?_⟩
    intro hu
    have := hmax _ hu
    omega
  · rintro ⟨h, hn⟩
    refine ⟨h, ?_⟩
    intro u hu
    by_contra hgt
    exact hn (hu.lower (by omega))

theorem optimum_color_bound (hg : Regular g) (hk : 2 ≤ k) (hc : Active g) :
    Optimum g k t ↔ Optimum g (min k 3) t := by
  rw [optimum_step, optimum_step, color_bound hg hk (t := t) (.inr hc),
    color_bound hg hk (t := t + 1) (.inr hc)]

/-- Under the nonpositive promise, the two tests determine the maximum
utility. The all-rebel case needs no separate assumption. -/
theorem trichotomy (hg : Regular g) (hk : 2 ≤ k) (hn : ¬ Feasible g 1 k) :
    (Optimum g k 0 ↔ Test g 0 k) ∧
    (Optimum g k (-1) ↔ ¬ Test g 0 k ∧ Test g (-1) k) ∧
    (Optimum g k (-2) ↔ ¬ Test g (-1) k) := by
  rw [test_iff hg hk (le_refl 0), test_iff hg hk (by decide : (-1 : ℤ) ≤ 0),
    optimum_step, optimum_step, optimum_step]
  change (Feasible g 0 k ∧ ¬ Feasible g 1 k ↔ Feasible g 0 k) ∧
    (Feasible g (-1) k ∧ ¬ Feasible g 0 k ↔ ¬ Feasible g 0 k ∧ Feasible g (-1) k) ∧
    (Feasible g (-2) k ∧ ¬ Feasible g (-1) k ↔ ¬ Feasible g (-1) k)
  exact ⟨and_iff_left hn, and_comm, and_iff_right (baseline hg hk)⟩

end FashionThree
end

noncomputable section
namespace FashionThree
open scoped Classical
variable {I : Type} [Fintype I] {g : Game I} {t : ℤ} {k : ℕ}

def Best (g : Game I) (k : ℕ) (t : ℤ) : Prop :=
  Playable g t k ∧ ∀ u : ℤ, Playable g u k → u ≤ t

theorem best_iff (hg : Regular g) : Best g k t ↔ Optimum g k t := by
  simp only [Best, Optimum, playable_iff hg.types]

/-- All feasible thresholds coincide, so this gives equality of optimal utilities. -/
theorem three_actions (hg : Regular g) (hk : 2 ≤ k) (hf : Active g) :
    (Playable g t k ↔ Playable g t (min k 3)) ∧
    (Best g k t ↔ Best g (min k 3) t) := by
  rw [playable_iff hg.types, playable_iff hg.types, best_iff hg, best_iff hg]
  exact ⟨color_bound hg hk (.inr hf), optimum_color_bound hg hk hf⟩

theorem three_intervals (hg : Regular g) (hk : 3 ≤ k) (hc : t ≤ 0 ∨ Active g) :
    Playable g t k ↔ IntervalTest g t :=
  (playable_iff hg.types).trans ((three_iff hg hk hc).trans interval_iff.symm)

/-- The answer at nonpositive utility expressed entirely in terms of two tests. -/
theorem answer (hg : Regular g) (hk : 2 ≤ k) (hn : ¬ Playable g 1 k) :
    (Best g k 0 ↔ Test g 0 k) ∧
    (Best g k (-1) ↔ ¬ Test g 0 k ∧ Test g (-1) k) ∧
    (Best g k (-2) ↔ ¬ Test g (-1) k) := by
  simp only [best_iff hg]
  exact trichotomy hg hk (fun h => hn ((playable_iff hg.types).mpr h))

theorem exhaustive (hg : Regular g) (hk : 2 ≤ k) (hn : ¬ Playable g 1 k) :
    Best g k 0 ∨ Best g k (-1) ∨ Best g k (-2) := by
  obtain ⟨h₀, h₁, h₂⟩ := answer hg hk hn
  by_cases hz : Test g 0 k
  · exact .inl (h₀.mpr hz)
  by_cases ho : Test g (-1) k
  · exact .inr (.inl (h₁.mpr ⟨hz, ho⟩))
  exact .inr (.inr (h₂.mpr ho))

end FashionThree
end

noncomputable section
namespace FashionThree

/-- Parts of sizes 1, 3 and 4. The last part has three conformists. -/
def sample : Game (Fin 3) := fun i =>
  if i = 0 then ⟨1, 0⟩ else if i = 1 then ⟨3, 0⟩ else ⟨4, 3⟩

theorem sample_regular : Regular sample := by
  constructor
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> simp only [deg, size, Fin.sum_univ_three] <;> decide
  · intro i; fin_cases i <;> decide

theorem sample_three : Fits sample 0 := by
  let a : Col (Fin 3) := fun i => ⟨1, if i = 2 then 1 else 0⟩
  let b : Col (Fin 3) := fun i => ⟨if i = 0 then 0 else 2, if i = 2 then 2 else 0⟩
  let c : Col (Fin 3) := fun i => ⟨if i = 2 then 1 else 0, 0⟩
  refine ⟨a, b, c, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> constructor <;>
      simp only [deg, ext, size, Fin.sum_univ_three, a] <;> decide
  · intro i; fin_cases i <;> constructor <;>
      simp only [deg, ext, size, Fin.sum_univ_three, b] <;> decide
  · intro i; fin_cases i <;> constructor <;>
      simp only [deg, ext, size, Fin.sum_univ_three, c] <;> decide
  · intro i; fin_cases i <;> simp only [a, b, c] <;> decide

/-- Any column serving conformists at threshold one would use at least
three positions in the first two parts and at most two in the last. -/
theorem sample_upper {k : ℕ} : ¬ Feasible sample 1 k := by
  rintro ⟨p, hp⟩
  have h (x : Fin k) : 3 * (p x 2).fan ≤ 2 * ((p x 0).qty + (p x 1).qty) := by
    have h0 := (hp.valid x 0).nonneg
    have h1 := (hp.valid x 1).nonneg
    have h2 := (hp.valid x 2).upper
    by_cases ha : 0 < (p x 2).fan
    · have h3 := (hp.valid x 2).pro ha
      have hr := (hp.valid x 1).con
      have hu := hp.sub x 0
      have hf : (p x 1).fan ≤ 0 := by
        change (p x 1).fan ≤ (sample 1).fan
        rw [← hp.fans 1]
        exact Finset.single_le_sum (f := fun y => (p y 1).fan)
          (fun y _ => (hp.valid y 1).lower) (Finset.mem_univ x)
      simp [deg, ext, size, Fin.sum_univ_three, sample] at h3 hr hu
      omega
    · omega
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, hp.fans,
    hp.total, hp.total] at hs
  simp [sample] at hs

theorem sample_two : Optimum sample 2 (-1) := by
  rw [optimum_step, show (-1 : ℤ) + 1 = 0 by decide,
    ← test_iff sample_regular (le_refl 2) (by decide : (-1 : ℤ) ≤ 0),
    ← test_iff sample_regular (le_refl 2) (le_refl 0)]
  simp only [Test, ite_true]
  constructor
  · refine ⟨fun i => if i = 2 then 2 else 1, ?_⟩
    intro i
    fin_cases i <;> simp only [deg, size, Fin.sum_univ_three] <;> decide
  · rintro ⟨v, hv⟩
    have h0 := hv 0
    have h1 := hv 1
    have h2 := hv 2
    simp [deg, size, Fin.sum_univ_three, sample] at h0 h1 h2
    omega

/-- The three-action bound cannot be reduced, even for nonpositive optima. -/
theorem sharp : Best sample 2 (-1) ∧ ∀ k : ℕ, 3 ≤ k → Best sample k 0 := by
  refine ⟨(best_iff sample_regular).mpr sample_two, ?_⟩
  intro k hk
  rw [best_iff sample_regular, optimum_step]
  exact ⟨sample_three.feasible hk, sample_upper⟩

end FashionThree
end

noncomputable section
namespace FashionThree
open scoped Classical
variable {I : Type} [Fintype I] [Nonempty I] {g : Game I} {k : ℕ} {t : ℤ}

/-- Give a single part a color of its own. Every other part sees at least one
vertex of this color, so a two-way split of the rest ensures positive utility. -/
theorem rebels_one (hg : Regular g) (hr : ¬ Active g) : Fits g 1 := by
  let a := Classical.arbitrary I
  let x : Col I := fun i => ⟨if i = a then (g a).qty else 0, 0⟩
  have hx : size x = (g a).qty := by simp [size, x]
  have hxqty (i : I) : (x i).qty ≤ (g i).qty := by
    by_cases h : i = a
    · subst i; simp [x]
    · simpa [x, h] using (hg.pos i).le
  refine split_rest_of (x := x) ?_ ?_ hxqty ?_
  · intro i
    have hq := hg.pos i
    refine ⟨le_rfl, ?_, fun h => (lt_irrefl (0 : ℤ) h).elim, ?_⟩
    · by_cases h : i = a
      · subst i; simpa [x] using hq.le
      · simp [x, h]
    · intro h
      by_cases he : i = a
      · subst i
        have hd := hg.degree a
        rw [show ext x a = 0 by simp [ext, hx, x]]
        omega
      · simp [x, he] at h
  · intro i
    exact le_antisymm (hg.types i).1 (le_of_not_gt (fun h => hr ⟨i, h⟩))
  · intro i hi
    have hn : i ≠ a := by
      rintro rfl
      simp [x] at hi
    have ha := hg.pos a
    rw [show ext x i = (g a).qty by simp [ext, hx, x, hn]]
    omega

/-- The same two tests work at every threshold with a conformist and at
every threshold up to one without a conformist. -/
theorem complete_test (hg : Regular g) (hk : 2 ≤ k) (hc : t ≤ 1 ∨ Active g) :
    Test g t k ↔ Playable g t k := by
  rw [playable_iff hg.types]
  unfold Test
  split
  · subst k
    exact (pair_test hg.types (.inr hg.pos)).symm.trans pair_feasible.symm
  · have hk3 : 3 ≤ k := by omega
    rw [interval_iff]
    by_cases ha : Active g
    · exact (three_iff hg hk3 (.inr ha)).symm
    have ht := hc.resolve_right ha
    have hf := rebels_one hg ha
    by_cases h : t ≤ 0
    · exact (three_iff hg hk3 (.inl h)).symm
    have he : t = 1 := by omega
    subst t
    exact iff_of_true hf (hf.feasible hk3)

theorem best_exists (hg : Regular g) (hk : 2 ≤ k) : ∃! u : ℤ, Best g k u := by
  let i := Classical.arbitrary I
  let P : ℕ → Prop := fun n => Feasible g (deg g i - n) k
  have hp : ∃ n, P n := by
    refine ⟨(deg g i + 2).toNat, ?_⟩
    exact (baseline hg hk).lower (by omega)
  have ho : Optimum g k (deg g i - Nat.find hp) := by
    refine ⟨Nat.find_spec hp, ?_⟩
    intro u hu
    have hd : u ≤ deg g i := by
      obtain ⟨p, h⟩ := hu
      exact h.degree hg i
    have h : P (deg g i - u).toNat := hu.lower (by omega)
    have hh := Nat.find_min' hp h
    omega
  exact ⟨_, (best_iff hg).mpr ho, fun y hy =>
    le_antisymm (ho.2 y ((best_iff hg).mp hy).1) (((best_iff hg).mp hy).2 _ ho.1)⟩

/-- The threshold tests themselves decide whether the optimum is positive.
In the other three cases they determine the exact optimum. -/
theorem classification (hg : Regular g) (hk : 2 ≤ k) :
    ((∃ t, Best g k t ∧ 0 < t) ↔ Test g 1 k) ∧
    (Best g k 0 ↔ Test g 0 k ∧ ¬ Test g 1 k) ∧
    (Best g k (-1) ↔ Test g (-1) k ∧ ¬ Test g 0 k) ∧
    (Best g k (-2) ↔ ¬ Test g (-1) k) := by
  have h1 := (complete_test hg hk (t := 1) (.inl le_rfl)).trans (playable_iff hg.types)
  rw [h1, test_iff hg hk (le_refl 0), test_iff hg hk (by decide : (-1 : ℤ) ≤ 0)]
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨t, hb, ht⟩
      exact ((best_iff hg).mp hb).1.lower (by omega)
    · intro hp
      obtain ⟨t, hb, -⟩ := best_exists hg hk
      have ht := ((best_iff hg).mp hb).2 1 hp
      exact ⟨t, hb, by omega⟩
  · rw [best_iff hg, best_iff hg, best_iff hg, optimum_step, optimum_step, optimum_step]
    exact ⟨Iff.rfl, Iff.rfl, and_iff_right (baseline hg hk)⟩

end FashionThree
end

#print axioms FashionThree.fiber
#print axioms FashionThree.fiber_sum
#print axioms FashionThree.color_count
#print axioms FashionThree.Playable
#print axioms FashionThree.play_nonneg
#print axioms FashionThree.play_pos
#print axioms FashionThree.play_ext
#print axioms FashionThree.playable_iff
#print axioms FashionThree.Regular
#print axioms FashionThree.Feasible.lower
#print axioms FashionThree.baseline
#print axioms FashionThree.Works.sub
#print axioms FashionThree.Works.degree
#print axioms FashionThree.Works.single
#print axioms FashionThree.compress
#print axioms FashionThree.three_iff
#print axioms FashionThree.color_bound
#print axioms FashionThree.Test
#print axioms FashionThree.test_iff
#print axioms FashionThree.Optimum
#print axioms FashionThree.optimum_step
#print axioms FashionThree.optimum_color_bound
#print axioms FashionThree.trichotomy
#print axioms FashionThree.Best
#print axioms FashionThree.best_iff
#print axioms FashionThree.three_actions
#print axioms FashionThree.three_intervals
#print axioms FashionThree.answer
#print axioms FashionThree.exhaustive
#print axioms FashionThree.sample
#print axioms FashionThree.sample_regular
#print axioms FashionThree.sample_three
#print axioms FashionThree.sample_upper
#print axioms FashionThree.sample_two
#print axioms FashionThree.sharp
#print axioms FashionThree.rebels_one
#print axioms FashionThree.complete_test
#print axioms FashionThree.best_exists
#print axioms FashionThree.classification
