import ClusterGame
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section
namespace FiveCenters
open Pt

private abbrev starters := team (fun _ => 0) none

private theorem mem_starters (p : Pt) : p ∈ starters ↔ p ∈ seeds := by
  simp [starters, team, extra, four, mainZ, nextZ, seeds]

private theorem seed_site {m : ℕ} {p : Pt} (hp : p ∈ seeds) : Site m p := by
  simp [seeds] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [Site]

variable {m : ℕ} {A : ℝ} {S : List Pt → Finset Pt → Prop} {C : Finset Pt}

-- At length five a single voter suffices to demand its own site.
private theorem forced_seeds (w : Winning m A S) (hs : S seeds C) : starters = C := by
  apply Finset.eq_of_subset_of_card_le _ (by rw [w.size hs]; decide)
  intro p hp
  have h := (mem_starters p).mp hp
  by_contra hn
  have hw : Wants m A C p p := by
    intro t ht
    have hne : p ≠ t := by
      rintro rfl
      exact hn ht
    have hpos := Nat.pos_of_ne_zero (mt (d_zero (m := m) p t).mp hne)
    rw [(d_zero p p).mpr rfl, Nat.cast_zero, mul_zero]
    exact_mod_cast hpos
  have hf := w.fair hs p (seed_site h)
  have hc := cnt_pos h hw
  rw [show seeds.length = 5 from rfl] at hf
  omega

private def Supported (p : Pt) := p ∈ seeds ∨ ∃ c, p = x c 0

private theorem supported_valid (hm : 0 < m) {p : Pt} (hp : Supported p) : Valid m p := by
  rcases hp with h | ⟨c, rfl⟩
  · have hs := seed_site (m := m) h
    cases p <;> first | exact hs | exact False.elim hs
  · exact Nat.le_of_lt hm

private theorem preferred {p y : Pt} (hp : Supported p) (hy : Site m y) :
    ∃ t ∈ starters, d m p t ≤ d m p y := by
  rcases hp with h | ⟨c, rfl⟩
  · exact ⟨p, (mem_starters p).mpr h, by rw [(d_zero p p).mpr rfl]; exact Nat.zero_le _⟩
  · refine ⟨z c 0, (mem_starters _).mpr (by cases c <;> simp [seeds]), ?_⟩
    cases y <;> simp [Site, d, xz, rad, far] at * <;> first | omega | split_ifs <;> omega

private theorem supported_fair {p : Pt} {V : List Pt} (hA : 1 ≤ A)
    (hv : ∀ q ∈ p :: V, Supported q) : Fair m A (p :: V) starters := by
  intro y hy
  have hzero : cnt (p :: V) (Wants m A starters y) ≤ cnt (p :: V) (fun _ => False) := by
    apply cnt_mono
    intro q hq hw
    obtain ⟨t, ht, hle⟩ := preferred (hv q hq) hy
    have hcast : (d m q t : ℝ) ≤ d m q y := by exact_mod_cast hle
    exact (hw t ht).not_ge (hcast.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hA))
  have he : cnt (p :: V) (fun _ => False) = 0 := by simp [cnt]
  rw [he] at hzero
  rw [Nat.eq_zero_of_le_zero hzero]
  simp

private theorem extend_seeds (hm : 0 < m) (hA : 1 ≤ A) (w : Winning m A S)
    (hs : S seeds starters) (L : List Pt) (hl : ∀ p ∈ L, Supported p) :
    S (L ++ seeds) starters := by
  induction L with
  | nil => exact hs
  | cons p L ih =>
    rw [List.cons_append]
    apply w.quiet (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)))
      (supported_valid hm (hl p List.mem_cons_self))
    apply supported_fair hA
    intro q hq
    rw [← List.cons_append] at hq
    exact (List.mem_append.mp hq).elim (hl q) Or.inl

private def arrivals : List Pt := [b, x false 0, x false 0, x true 0, x true 0]

private theorem arrivals_supported : ∀ p ∈ arrivals, Supported p := by
  simp [arrivals, Supported, seeds]

theorem start_game (hm : 0 < m) (hA : 1 ≤ A) (w : Winning m A S) (hs : S seeds C) :
    ∃ V, Good m 2 (fun _ => 0) none V ∧ S V (team (fun _ => 0) none) := by
  have he := forced_seeds w hs
  subst C
  have hv : ∀ p ∈ arrivals ++ seeds, Supported p := fun p hp =>
    (List.mem_append.mp hp).elim (arrivals_supported p) Or.inl
  refine ⟨arrivals ++ seeds, ?_, extend_seeds hm hA w hs arrivals arrivals_supported⟩
  refine ⟨⟨fun _ => Nat.zero_le _, by simp⟩, by decide, rfl,
    fun p hp => supported_valid hm (hv p hp), ?_, ?_, ?_, ?_, ?_⟩
  · simp [arrivals, seeds]
  · intro c
    cases c <;> simp [arrivals, seeds, cnt_cons, Core]
  · intro c
    cases c <;> simp [arrivals]
  · intro t ht hn
    have hmiss : t ∉ arrivals ++ seeds := by
      intro h
      rcases hv t h with hseed | ⟨c, rfl⟩
      · exact hn ((mem_starters _).mpr hseed)
      · exact ht
    rw [atPt_zero hmiss]
    decide
  · intro c j hj
    simp [arrivals, seeds, show j ≠ 0 by omega, show j ≠ 1 by omega]

#print axioms start_game

end FiveCenters
end

/-! Every proper prefix of a stage is quiet. -/
noncomputable section
namespace FiveCenters
open Pt
open scoped Classical

variable {m g : ℕ} {u : Bool → ℕ} {e : Option Bool} {a : Bool}
  {V W : List Pt} {A : ℝ} {f t l p i j : ℕ}

theorem Book.valid {w : Bool → ℕ} (bk : Book V W w a f t l p i j)
    (hv : ∀ q ∈ V, Valid m q) (hw : ∀ c, w c ≤ m) (q : Pt) (hq : q ∈ W) :
    Valid m q := by
  rcases bk.mem hq with ho | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact hv q ho
  · exact Nat.le_succ_of_le (hw c)
  · exact Nat.succ_le_succ (hw c)
  · exact hw c

theorem Book.origin {w : Bool → ℕ} (bk : Book V W w a f t l p i j)
    (hv : ∀ c, o c ∉ V) (c : Bool) : o c ∉ W := by
  intro hc
  rcases bk.mem hc with ho | ⟨d, hd⟩ | ⟨d, hd⟩ | ⟨d, hd⟩
  · exact hv _ ho
  · cases hd
  · cases hd
  · cases hd

private theorem below_quota (good : Good m g u e V)
    (bk : Book V W (inc u a) a f t l p i j) (hp : 5*p < W.length)
    {y : Pt} (hy : Site m y) (hn : y ∉ team u e) :
    5 * atPt W y < W.length := by
  have hf : mainZ (inc u a) false ≠ y := fun q => hn (q ▸ inc_main u e a false)
  have ht : mainZ (inc u a) true ≠ y := fun q => hn (q ▸ inc_main u e a true)
  have hl : nextZ (inc u a) (!a) ≠ y := fun q => hn (q ▸ inc_wait u e a)
  have hx (c : Bool) : x c (inc u a c) ≠ y := by
    intro he
    subst y
    exact hy
  have he : atPt W y = atPt V y + if nextZ (inc u a) a = y then p else 0 := by
    simp [atPt, bk _, hf, ht, hl, hx]
  rw [he]
  split
  · rename_i eq
    subst y
    have hz : nextZ (inc u a) a ∉ V := by
      apply good.future
      simp [inc]
    rw [atPt_zero hz]
    omega
  · have := good.small y hy hn
    have := good.total
    have := bk.size
    omega

theorem quiet_prefix (hm : 0 < m) (hA : (m : ℝ) ≤ A)
    (good : Good m g u e V) (h : Moving m u e) (r : Ready e a)
    (bk : Book V W (inc u a) a f t l p i j) (hp : 5*p < W.length)
    (hi : 5*(g+i) ≤ W.length + 4) (hj : 5*(g+j) ≤ W.length + 4) :
    Fair m A W (team u e) := by
  have hv := bk.valid good.valid (inc_bound good.layout h r)
  have ho := bk.origin good.origin
  have containment (y : Pt) (hy : Site m y) (q : Pt) (hq : q ∈ W)
      (hw : Wants m A (team u e) y q) :=
    wants_cases hm hA good.layout h hy (hv _ hq) (fun c eq => ho c (eq ▸ hq)) hw
  intro y hy
  by_cases hmem : y ∈ team u e
  · have h1 : 1 ≤ A := le_trans (by exact_mod_cast hm : (1:ℝ) ≤ m) hA
    have he : cnt W (Wants m A (team u e) y) = 0 := by
      apply Nat.eq_zero_of_le_zero
      have hle : cnt W (Wants m A (team u e) y) ≤ cnt W (fun _ => False) := by
        apply cnt_mono
        intro q _ hw
        have hz : (0:ℝ) ≤ d m q y := Nat.cast_nonneg _
        exact (not_lt_of_ge (le_mul_of_one_le_left hz h1)) (hw y hmem)
      simpa [cnt] using hle
    omega
  by_cases ht : ∃ c, y = o c
  · obtain ⟨c, rfl⟩ := ht
    have he : cnt W (Wants m A (team u e) (o c)) < cnt W (Core c) := by
      apply cnt_lt _ (bk.old (good.fixed c)) _ ⟨0, rfl⟩
      · intro q hq hw
        rcases containment (o c) hy q hq hw with rfl | ⟨d, k, he, hq', _⟩
        · exact (ho _ hq).elim
        · cases he
          exact ⟨k, hq'⟩
      · intro hw
        rcases containment (o c) hy _ (bk.old (good.fixed c)) hw with he | ⟨d,k,_,he,hk⟩
        · cases he
        · cases he
          omega
    rw [bk.core, good.core] at he
    cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at he <;> omega
  · have he : cnt W (Wants m A (team u e) y) ≤ atPt W y := by
      apply cnt_mono
      intro q hq hw
      rcases containment y hy q hq hw with eq | ⟨c, _, he, _⟩
      · exact eq
      · exact (ht ⟨c, he⟩).elim
    have := below_quota good bk hp hy hmem
    omega

#print axioms quiet_prefix

end FiveCenters
end

/-! Play one stage, keeping the centers fixed until the last insertion. -/
noncomputable section
namespace FiveCenters
open Pt
open scoped Classical

section
variable {V W : List Pt} {w : Bool → ℕ} {a : Bool} {f t l p i j : ℕ}

private theorem Book.pushFalseZ (h : Book V W w a f t l p i j) :
    Book V (mainZ w false :: W) w a (f+1) t l p i j := by
  intro P
  rw [cnt_cons, h P]
  by_cases hp : P (mainZ w false) <;> simp only [hp, ite_true, ite_false] <;> omega

private theorem Book.pushTrueZ (h : Book V W w a f t l p i j) :
    Book V (mainZ w true :: W) w a f (t+1) l p i j := by
  intro P
  rw [cnt_cons, h P]
  by_cases hp : P (mainZ w true) <;> simp only [hp, ite_true, ite_false] <;> omega

private theorem Book.pushOther (h : Book V W w a f t l p i j) :
    Book V (nextZ w (!a) :: W) w a f t (l+1) p i j := by
  intro P
  rw [cnt_cons, h P]
  by_cases hp : P (nextZ w (!a)) <;> simp only [hp, ite_true, ite_false] <;> omega

private theorem Book.pushChosen (h : Book V W w a f t l p i j) :
    Book V (nextZ w a :: W) w a f t l (p+1) i j := by
  intro P
  rw [cnt_cons, h P]
  by_cases hp : P (nextZ w a) <;> simp only [hp, ite_true, ite_false] <;> omega

private theorem Book.pushFalseX (h : Book V W w a f t l p i j) :
    Book V (x false (w false) :: W) w a f t l p (i+1) j := by
  intro P
  rw [cnt_cons, h P]
  by_cases hp : P (x false (w false)) <;> simp only [hp, ite_true, ite_false] <;> omega

private theorem Book.pushTrueX (h : Book V W w a f t l p i j) :
    Book V (x true (w true) :: W) w a f t l p i (j+1) := by
  intro P
  rw [cnt_cons, h P, Nat.add_assoc]
  by_cases hp : P (x true (w true)) <;> simp [hp]

end

private theorem block {m n : ℕ} {A : ℝ} {S : List Pt → Finset Pt → Prop}
    {C : Finset Pt} {q : Pt} (win : Winning m A S) (hv : Valid m q)
    (P : ℕ → List Pt → Prop) (start : ∃ W, S W C ∧ P 0 W)
    (step : ∀ {k W}, P k W → P (k+1) (q :: W))
    (fair : ∀ {k W}, k ≤ n → P k W → Fair m A W C) :
    ∃ W, S W C ∧ P n W := by
  suffices ∀ k ≤ n, ∃ W, S W C ∧ P k W from this n le_rfl
  intro k
  induction k with
  | zero => exact fun _ => start
  | succ k ih =>
    intro hk
    obtain ⟨W, hs, h⟩ := ih (by omega)
    exact ⟨q :: W, win.quiet hs hv (fair hk (step h)), step h⟩

theorem play_stage {m g : ℕ} {w : Bool → ℕ} {a : Bool} {A : ℝ}
    {S : List Pt → Finset Pt → Prop} {C : Finset Pt} {V : List Pt}
    (win : Winning m A S) (hs : S V C) (hg : 0 < g) (hlen : V.length = 5*g)
    (hw : ∀ c, w c ≤ m)
    (quiet : ∀ W f t l p i j, Book V W w a f t l p i j → 5 * p < W.length →
      5 * (g+i) ≤ W.length + 4 → 5 * (g+j) ≤ W.length + 4 → Fair m A W C) :
    ∃ W D, S W D ∧ Update m A W C D ∧ Full g V W w a := by
  have vm (c : Bool) : Valid m (mainZ w c) := Nat.le_succ_of_le (hw c)
  have vn (c : Bool) : Valid m (nextZ w c) := Nat.succ_le_succ (hw c)
  have vx (c : Bool) : Valid m (x c (w c)) := hw c
  have start : Book V V w a 0 0 0 0 0 0 := by intro P; simp
  have first := block (n := g) win (vm false)
    (fun k W => Book V W w a k 0 0 0 0 0) ⟨V, hs, start⟩ Book.pushFalseZ (by
      intro k W hk h
      apply quiet _ _ _ _ _ _ _ h <;> rw [h.size, hlen] <;> omega)
  have second := block (n := g) win (vm true)
    (fun k W => Book V W w a g k 0 0 0 0) first Book.pushTrueZ (by
      intro k W hk h
      apply quiet _ _ _ _ _ _ _ h <;> rw [h.size, hlen] <;> omega)
  have third := block (n := 15*g) win (vn (!a))
    (fun k W => Book V W w a g g k 0 0 0) second Book.pushOther (by
      intro k W hk h
      apply quiet _ _ _ _ _ _ _ h <;> rw [h.size, hlen] <;> omega)
  have fourth := block (n := g) win (vn a)
    (fun k W => Book V W w a g g (15*g) k 0 0) third Book.pushChosen (by
      intro k W hk h
      apply quiet _ _ _ _ _ _ _ h <;> rw [h.size, hlen] <;> omega)
  -- The two core arrivals are quiet even in the last round.
  have pair (r : ℕ) (hr : r < 9*g)
      (prev : ∃ W, S W C ∧ Book V W w a g g (15*g) (g+r) r r) :
      ∃ W, S W C ∧ Book V W w a g g (15*g) (g+r) (r+1) (r+1) := by
    obtain ⟨W, sw, h⟩ := prev
    have hf := h.pushFalseX
    have sf := win.quiet sw (vx false) (by
      apply quiet _ _ _ _ _ _ _ hf <;> rw [hf.size, hlen] <;> omega)
    have ht := hf.pushTrueX
    exact ⟨_, win.quiet sf (vx true) (by
      apply quiet _ _ _ _ _ _ _ ht <;> rw [ht.size, hlen] <;> omega), ht⟩
  have rounds : ∀ r < 9*g, ∃ W, S W C ∧ Book V W w a g g (15*g) (g+r) r r := by
    intro r
    induction r with
    | zero => exact fun _ => fourth
    | succ r ih =>
      intro hr
      have hr' : r < 9*g := by omega
      obtain ⟨W, sw, h⟩ := pair r hr' (ih hr')
      have hn := h.pushChosen
      exact ⟨_, win.quiet sw (vn a) (by
        apply quiet _ _ _ _ _ _ _ hn <;> rw [hn.size, hlen] <;> omega), hn⟩
  have last : 9*g - 1 < 9*g := by omega
  obtain ⟨W, sw, h⟩ := pair _ last (rounds _ last)
  obtain ⟨D, sd, hu⟩ := win.react sw _ (vn a)
  refine ⟨_, D, sd, hu, ?_⟩
  have hn := h.pushChosen
  rw [show g + (9*g - 1) + 1 = 10*g by omega, show 9*g - 1 + 1 = 9*g by omega] at hn
  exact hn

#print axioms play_stage

end FiveCenters
end

/-! At the last arrival, every successful update keeps both new pairs. -/
noncomputable section
namespace FiveCenters
open Pt
open scoped Classical

variable {m g : ℕ} {u : Bool → ℕ} {e : Option Bool} {a : Bool}
  {V W : List Pt} {A : ℝ} {D : Finset Pt}

private theorem after_length (good : Good m g u e V)
    (bk : Full g V W (inc u a) a) : W.length = 5*(10*g) := by
  unfold Full at bk
  have := bk.size
  have := good.total
  omega

private theorem after_good (good : Good m g u e V)
    (bk : Full g V W (inc u a) a) {f : Option Bool} (lf : Layout m (inc u a) f) :
    Good m (10*g) (inc u a) f W := by
  have hg := good.positive
  have ht := after_length good bk
  unfold Full at bk
  refine ⟨lf, by omega, ht, bk.valid good.valid lf.bound,
    bk.origin good.origin, ?_, fun c => bk.old (good.fixed c), ?_, ?_⟩
  · intro c
    rw [bk.core, good.core]
    split <;> omega
  · intro y hy hn
    have hm (c : Bool) : mainZ (inc u a) c ≠ y := fun q => hn (q ▸ main_mem (inc u a) f c)
    have ht' (c : Bool) : nextZ (inc u a) c ≠ y := fun q => hn (q ▸ next_mem (inc u a) f c)
    have hx (c : Bool) : x c (inc u a c) ≠ y := by
      intro h
      subst y
      exact hy
    have he : atPt W y = atPt V y := by
      simp [atPt, bk _, hm, ht', hx]
    rw [he]
    have hh : atPt V y ≤ V.length := cnt_le _ _
    have := good.total
    omega
  · intro c j hj hn
    have hu : u c ≤ inc u a c := by unfold inc; split <;> omega
    rcases bk.mem hn with hv | ⟨d, hd⟩ | ⟨d, hd⟩ | ⟨d, hd⟩
    · exact good.future c j (by omega) hv
    · simp only [mainZ, z.injEq] at hd
      rcases hd with ⟨rfl, rfl⟩
      omega
    · simp only [nextZ, z.injEq] at hd
      rcases hd with ⟨rfl, rfl⟩
      omega
    · cases hd

theorem mandatory {y : Pt} (hf : Fair m A W D) (hy : Site m y)
    (hc : W.length ≤ 5 * atPt W y) : y ∈ D := by
  by_contra hn
  have hs : atPt W y ≤ cnt W (Wants m A D y) := by
    apply cnt_mono
    intro q _ eq t hm
    subst q
    have hne : y ≠ t := fun e => hn (e.symm ▸ hm)
    have hp := Nat.pos_of_ne_zero (mt (d_zero (m := m) y t).mp hne)
    rw [(d_zero (m := m) y y).mpr rfl, Nat.cast_zero, mul_zero]
    exact_mod_cast hp
  have := hf y hy
  omega

private theorem full_next {w : Bool → ℕ} (bk : Full g V W w a)
    (c : Bool) {P : Pt → Prop} (hp : P (nextZ w c)) : 10*g ≤ cnt W P := by
  unfold Full at bk
  rw [bk P]
  by_cases h : c = a
  · subst c
    rw [ite_eq_left hp]
    omega
  · have hc : c = !a := by cases a <;> cases c <;> simp_all
    subst c
    rw [ite_eq_left hp]
    omega

private theorem full_main {w : Bool → ℕ} (bk : Full g V W w a)
    (c : Bool) {P : Pt → Prop} (hp : P (mainZ w c)) (hq : P (x c (w c))) :
    10*g ≤ cnt W P := by
  unfold Full at bk
  rw [bk P]
  cases c <;> rw [ite_eq_left hp, ite_eq_left hq] <;> omega

theorem forced_pair (good : Good m g u e V) (h : Moving m u e) (r : Ready e a)
    (bk : Full g V W (inc u a) a) (hf : Fair m A W D) (hc : D.card = 5)
    (hu : Update m A W (team u e) D) :
    ∃ f, Good m (10*g) (inc u a) f W ∧ D = team (inc u a) f := by
  let w := inc u a
  let y := nextZ w a
  have hn : y ∉ team u e := pending_new good.layout r
  have ht := after_length good bk
  have hy : Site m y := Nat.succ_le_succ (inc_bound good.layout h r a)
  have hp : y ∈ D := by
    apply mandatory hf hy
    have he : 10*g ≤ atPt W y := full_next bk a (P := (· = y)) rfl
    omega
  rcases hu with he | ⟨_, q, _, hd, hr⟩
  · exact (hn (he ▸ hp)).elim
  have eq : y = q := (Finset.mem_insert.mp (hd hp)).resolve_right hn
  subst q
  have hm (c : Bool) : mainZ w c ∈ D := by
    apply hr _ (Finset.mem_insert_of_mem (inc_main u e a c))
    refine ⟨rad (w c), ?_⟩
    have bh := balls good.layout h r c
    have he := full_main bk c bh.1 bh.2.1
    rw [ht]
    exact Nat.mul_le_mul_left 5 he
  have he (c : Bool) : nextZ w c ∈ D := by
    by_cases hc' : c = a
    · subst c
      exact hp
    have hw : c = !a := by cases a <;> cases c <;> simp_all
    have hn' : nextZ w c ∈ team u e := by rw [hw]; exact inc_wait u e a
    apply hr _ (Finset.mem_insert_of_mem hn')
    refine ⟨0, ?_⟩
    rw [ht]
    exact Nat.mul_le_mul_left 5 (full_next bk c (balls good.layout h r c).2.2)
  obtain ⟨f, lf, eq⟩ := advance_layout good.layout h r hc hd hm he
  exact ⟨f, after_good good bk lf, eq⟩

#print axioms mandatory
#print axioms forced_pair

end FiveCenters
end

noncomputable section
namespace FiveCenters
open Pt

private theorem terminal_distance {m : ℕ} {u : Bool → ℕ} {e : Option Bool} {c : Bool}
    (ready : Ready e c) (last : u c = m) (i : ℕ) {t : Pt} (ht : t ∈ team u e) :
    2 * m + 2 ≤ d m (x c i) t := by
  have distant : 2 * m + 2 ≤ far m := by unfold far; omega
  have hz (a : Bool) (j : ℕ) (hj : c = a → m ≤ j) :
      2 * m + 2 ≤ d m (x c i) (z a j) := by
    by_cases h : c = a
    · have := hj h
      simp only [d, ite_eq_left h, xz, rad]
      omega
    · simpa [d, h] using distant
  simp only [team, four, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · cases e with
    | none => exact distant
    | some a => exact hz a _ (fun h => (ready (congrArg some h.symm)).elim)
  all_goals
    apply hz
    rintro rfl
    omega

theorem must_move {m g : ℕ} {A : ℝ} {u : Bool → ℕ} {e : Option Bool} {V : List Pt}
    (hA : A < (m : ℝ) + 1) (good : Good m g u e V)
    (hf : Fair m A V (team u e)) : Moving m u e := by
  intro c ready
  by_contra h
  have last := Nat.le_antisymm (good.layout.bound c) (Nat.le_of_not_lt h)
  have hcnt : cnt V (Core c) ≤ cnt V (Wants m A (team u e) (o c)) := by
    apply cnt_mono
    rintro _ _ ⟨i, rfl⟩ t ht
    have hd := terminal_distance ready last i ht
    have hr : 2 * (m : ℝ) + 2 ≤ (d m (x c i) t : ℝ) := by exact_mod_cast hd
    refine lt_of_lt_of_le ?_ hr
    simp [d]
    linarith
  have unfair := hf (o c) trivial
  rw [good.total] at unfair
  rw [good.core] at hcnt
  omega

private theorem exists_ready (e : Option Bool) : ∃ a, Ready e a := by
  by_cases h : e = some true
  · exact ⟨false, by simp [Ready, h]⟩
  · exact ⟨true, h⟩

theorem no_infinite_play {m : ℕ} {A : ℝ} {S : List Pt → Finset Pt → Prop}
    (hA : A < (m : ℝ) + 1) (win : Winning m A S)
    (step : ∀ {g u e V}, Good m g u e V → S V (team u e) → Moving m u e →
      ∀ a, Ready e a → ∃ W f, Good m (10*g) (inc u a) f W ∧ S W (team (inc u a) f))
    {g u e V} (good : Good m g u e V) (hs : S V (team u e)) : False := by
  generalize h : 2 * m - u true - u false = n
  induction n using Nat.strong_induction_on generalizing g u e V with
  | h n ih =>
    obtain ⟨a, ready⟩ := exists_ready e
    have moving := must_move hA good (win.fair hs)
    obtain ⟨W, f, next, hs'⟩ := step good hs moving a ready
    have dec : 2 * m - inc u a true - inc u a false < n := by
      have := moving a ready
      have ht := good.layout.bound true
      have hf := good.layout.bound false
      cases a <;> simp only [inc, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;> omega
    exact ih _ dec next hs' rfl

#print axioms must_move
#print axioms no_infinite_play

end FiveCenters
end

/-! Finite adversarial play at a prescribed approximation factor. -/
noncomputable section
namespace FiveCenters
open Pt

variable {m : ℕ} {A : ℝ}

theorem no_winner (hm : 0 < m) (hA : (m : ℝ) ≤ A) (ha : A < (m : ℝ) + 1)
    {S : List Pt → Finset Pt → Prop} (win : Winning m A S) (C : Finset Pt) :
    ¬ S seeds C := by
  intro hs
  have h1 : 1 ≤ A := le_trans (by exact_mod_cast hm : (1:ℝ) ≤ m) hA
  obtain ⟨V, good, sv⟩ := start_game hm h1 win hs
  refine no_infinite_play ha win ?_ good sv
  intro g u e L gl sl h a r
  obtain ⟨W, D, sd, upd, bk⟩ := play_stage (a := a) win sl gl.positive gl.total
    (inc_bound gl.layout h r) (fun _ _ _ _ _ _ _ => quiet_prefix hm hA gl h r)
  obtain ⟨f, gw, eq⟩ := forced_pair gl h r bk (win.fair sd) (win.size sd) upd
  exact ⟨W, f, gw, eq ▸ sd⟩

/-- A finite derivation of failure. Each insertion is chosen before the
new set is observed. Different responses may lead to different continuations. -/
inductive Defeat (m : ℕ) (A : ℝ) (rule : List Pt → Finset Pt → Finset Pt → Prop) :
    List Pt → Finset Pt → Prop where
  | loss {V C} (bad : ¬ (C.card = 5 ∧ (∀ y ∈ C, Site m y) ∧ Fair m A V C)) :
      Defeat m A rule V C
  | insert {V C} (p : Pt) (valid : Valid m p)
      (all : ∀ D, rule (p :: V) C D → Defeat m A rule (p :: V) D) :
      Defeat m A rule V C

theorem forced_defeat (hm : 0 < m) (hA : (m : ℝ) ≤ A) (ha : A < (m : ℝ) + 1)
    {rule : List Pt → Finset Pt → Finset Pt → Prop}
    (sub : ∀ V C D, rule V C D → Update m A V C D) (C : Finset Pt) :
    Defeat m A rule seeds C := by
  let S := fun V D => ¬ Defeat m A rule V D
  have ok {V D} (h : S V D) :
      D.card = 5 ∧ (∀ y ∈ D, Site m y) ∧ Fair m A V D :=
    Classical.byContradiction (fun hn => h (.loss hn))
  have win : Winning m A S := by
    refine ⟨fun h => (ok h).2.2, fun h => (ok h).1, fun h => (ok h).2.1, ?_⟩
    intro V D h p hp
    by_contra hn
    exact h (.insert p hp (fun E he => Classical.byContradiction
      (fun hem => hn ⟨E, hem, sub _ _ _ he⟩)))
  exact Classical.byContradiction (no_winner hm hA ha win C)

/-- The choice between nearest assignments and greedy capture can depend
on the entire history. An update may add any feasible candidate. -/
def Reactive (m : ℕ) (A : ℝ) (V : List Pt) (C D : Finset Pt) : Prop :=
  D = C ∨ (¬ Fair m A V C ∧ ∃ y, Site m y ∧ D ⊆ insert y C ∧
    ((∀ t ∈ insert y C, t ∉ D → ∃ L, NearestAssignment m V (insert y C) L ∧
        5 * atPt (L.map Prod.snd) t < V.length) ∨ GCTrace m V.length (insert y C) D V))

theorem reactive_update (V : List Pt) (C D : Finset Pt) (h : Reactive m A V C D) :
    Update m A V C D := by
  rcases h with eq | ⟨hf, y, hy, hs, hd⟩
  · exact Or.inl eq
  · exact Or.inr ⟨hf, y, hy, hs, hd.elim retains_lsc retains_gc⟩

/-- For every real target at least one, a finite metric defeats every
initial choice and every permitted response, with five centers. -/
theorem five_centers (A : ℝ) (hA : 1 ≤ A) :
    ∃ m : ℕ, 0 < m ∧ Set.Finite {p : Pt | Valid m p} ∧
      (∀ p, Site m p → Valid m p) ∧ (∀ p ∈ seeds, Valid m p) ∧
      (∀ p q, d m p q = 0 ↔ p = q) ∧ (∀ p q, d m p q = d m q p) ∧
      (∀ p q r, Valid m p → Valid m q → Valid m r → d m p r ≤ d m p q + d m q r) ∧
      ∀ C, Defeat m A (Reactive m A) seeds C := by
  let m := ⌊A⌋₊
  have hm : 0 < m := Nat.floor_pos.mpr hA
  refine ⟨m, hm, valid_finite m, ?_, ?_, d_zero, d_symm,
    fun _ _ _ hp hq hr => d_triangle hp hq hr, ?_⟩
  · intro p
    cases p <;> simp [Site, Valid]
  · intro p hp
    simp [seeds] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [Valid]
  · exact forced_defeat hm (Nat.floor_le (by linarith : 0 ≤ A))
      (Nat.lt_floor_add_one A) reactive_update

#print axioms no_winner
#print axioms forced_defeat
#print axioms reactive_update
#print axioms five_centers

end FiveCenters
end
