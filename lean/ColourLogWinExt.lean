import ColourLogExtension
import ColourLogWin
import Mathlib.Tactic.IntervalCases

/-! Lemma A: the extension lemma with time windows. Time runs backwards: a step has the index
`t` = number of steps after it. -/
namespace ColourFormal
open Classical

variable {V C : Type*} {G : SimpleGraph V} {L : V → Finset C}

/-- Bookkeeping when `t` steps remain and `R` events remain in the window `[lo, hi)`: `n` regular
moves, `q` of them assisted, `h` events so far, free look-ahead `g`. The three cases are: before,
inside and after the window. -/
def Num (c p lo hi t R n q g h : ℕ) : Prop :=
  q ≤ p ∧
  ((q = 0 ∧ g + 1 ≤ c ∧ c * n ≤ h + g ∧ (p = 0 ∨ (c + 1) * p + c ≤ R)) ∨
   (0 < p ∧ t < hi ∧ g ≤ c ∧ c * n + q ≤ h + g ∧
      (q = p ∨ (c + 1) * p + 1 + g + (c + 1) * (c * n) ≤ (c + 1) * (h + g) + R)) ∨
   (0 < p ∧ t ≤ lo ∧ ((c * n + p ≤ h + g ∧ g ≤ c) ∨ (c * n + p ≤ h + g + 1 ∧ g + 1 ≤ c))))

/-- the pending step `t` lies in the window -/
def InW (p lo hi t : ℕ) : Prop := 0 < p ∧ lo ≤ t ∧ t < hi

/-- a regular move is due at step `t` -/
def Due (c p lo hi t R n q g h : ℕ) : Prop :=
  g = 0 ∧ 1 ≤ h ∧ ∃ R', R' ≤ R + (if lo ≤ t ∧ t < hi then 1 else 0) ∧
    Num c p lo hi (t + 1) R' n q 0 (h - 1)

variable {c p lo hi t R R' n q g h : ℕ}

theorem Num.skip (H : Num c p lo hi (t + 1) R n q g h) : Num c p lo hi t R n q g h := by
  unfold Num at *; omega

theorem Num.advance (hc : 1 ≤ c) (hc5 : c ≤ 5)
    (hR : R' ≤ R + (if lo ≤ t ∧ t < hi then 1 else 0))
    (H : Num c p lo hi (t + 1) R' n q g h) : Num c p lo hi t R n q (g - 1) (h + 1) := by
  unfold Num at *
  interval_cases c <;> split_ifs at hR <;> omega

theorem Num.ordinary (hc : 1 ≤ c) (hc5 : c ≤ 5)
    (H : Due c p lo hi t R n q g h) (hR : t ≤ lo → R = 0)
    (hn : ¬ (InW p lo hi t ∧ q < p)) : Num c p lo hi t R (n + 1) q (c - 1) h := by
  obtain ⟨rfl, h1, R'', h2, H⟩ := H
  unfold Num InW at *
  interval_cases c <;> split_ifs at h2 <;> omega

theorem Num.assisted (hc : 1 ≤ c) (hc5 : c ≤ 5) (H : Due c p lo hi t R n q g h)
    (hJ : InW p lo hi t) (hn : q < p) : Num c p lo hi t R (n + 1) (q + 1) c h := by
  obtain ⟨rfl, h1, R'', h2, H⟩ := H
  unfold Num InW at *
  interval_cases c <;> split_ifs at h2 <;> omega

theorem Num.yield (hc : 1 ≤ c) (hc5 : c ≤ 5) (hR : t < lo → R = 0)
    (H : Num c p lo hi t R n q g h) (hJ : ¬ InW p lo hi t) :
    Num c p lo hi t R n q (c - 1) h := by
  unfold Num InW at *
  interval_cases c <;> omega

theorem Num.final (hc : 1 ≤ c) (hc5 : c ≤ 5) (H : Num c p lo hi 0 0 n q g h) :
    c * n + p ≤ h + c ∧ (p = 0 → c * n + 1 ≤ h + c) := by
  unfold Num at *
  interval_cases c <;> omega

/-- Clearing colour `b` from the `H`-neighbours of `x`, for abstract bookkeeping `N`, `P`. -/
theorem clearW {W H : Finset V} (hHW : H ⊆ W) (hL : ∀ v ∈ W, 6 ≤ (L v).card)
    (c p : V → ℕ) (par : V → V) (E : V → List C) (x : V) (b : C) (J : V → Prop)
    (N P : V → ℕ → ℕ → ℕ → Prop)
    (hc : ∀ v ∈ H, 1 ≤ c v ∧ dg G W v + c v = 5)
    (hpar : ∀ v ∈ H, 0 < p v → par v ∈ H ∧ G.Adj v (par v))
    (hJ : ∀ v ∈ H, 0 < p v → J v → ¬ J (par v))
    (ord : ∀ v ∈ H, ∀ n q g, P v n q g → ¬ (J v ∧ q < p v) → N v (n + 1) q (c v - 1))
    (ass : ∀ v ∈ H, ∀ n q g, P v n q g → J v → q < p v → N v (n + 1) (q + 1) (c v))
    (yld : ∀ v ∈ H, ∀ n q g, N v n q g → ¬ J v → N v n q (c v - 1)) :
    ∀ (N₀ : ℕ) (f : V → C) (n q y g : V → ℕ),
      (H.filter (fun v => f v = b ∧ G.Adj x v)).card ≤ N₀ → Proper G L W f →
      (∀ v ∈ H, f v ∉ (E v).take (g v) ∧ N v (n v) (q v) (g v)) →
      (∀ v ∈ H, f v = b → G.Adj x v → P v (n v) (q v) (g v)) →
      (∀ v ∈ H, y v ≤ ∑ u ∈ H.filter (fun u => par u = v), q u) →
      ∃ (l : List (V × C)) (n' q' y' g' : V → ℕ), Valid G L W f l ∧ (∀ v, v ∉ H → cnt v l = 0) ∧
        (∀ v ∈ H, run f l v ∉ (E v).take (g' v) ∧ N v (n' v) (q' v) (g' v)) ∧
        (∀ v ∈ H, G.Adj x v → run f l v ≠ b) ∧
        (∀ v ∈ H, y' v ≤ ∑ u ∈ H.filter (fun u => par u = v), q' u) ∧
        (∀ v ∈ H, cnt v l + n v + y v = n' v + y' v) := by
  intro N₀
  induction N₀ with
  | zero =>
    intro f n q y g hN hf hG hP hY
    refine ⟨[], n, q, y, g, trivial, fun _ _ => rfl, hG, ?_, hY, fun v _ => by simp⟩
    intro v hv hxv hb
    have : v ∈ H.filter (fun v => f v = b ∧ G.Adj x v) := by simp [hv, hxv]; exact hb
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hN)] at this
    simp at this
  | succ N₀ ih =>
    intro f n q y g hN hf hG hP hY
    by_cases hex : ∃ v ∈ H, f v = b ∧ G.Adj x v
    swap
    · push Not at hex
      exact ⟨[], n, q, y, g, trivial, fun _ _ => rfl, hG, fun v hv hx hb => hex v hv hb hx, hY,
        fun v _ => by simp⟩
    obtain ⟨v, hv, hvb, hxv⟩ := hex
    have hPv := hP v hv hvb hxv
    obtain ⟨hc1, hc5⟩ := hc v hv
    -- generic facts about one move
    have sumMono : ∀ (q1 : V → ℕ), (∀ u, q u ≤ q1 u) → ∀ w,
        ∑ u ∈ H.filter (fun u => par u = w), q u ≤
        ∑ u ∈ H.filter (fun u => par u = w), q1 u := by
      intro q1 h1 w
      exact Finset.sum_le_sum fun u _ => h1 u
    have hn1 : ∀ u, q u ≤ Function.update q v (q v + 1) u := by
      intro u; by_cases hu : u = v
      · subst hu; simp
      · simp [hu]
    have hfilter : ∀ f' : V → C, f' v ≠ b → (∀ u ∈ H, f' u = b → f u = b) →
        (H.filter (fun v => f' v = b ∧ G.Adj x v)).card ≤ N₀ := by
      intro f' h1 h2
      have : H.filter (fun v => f' v = b ∧ G.Adj x v) ⊂ H.filter (fun v => f v = b ∧ G.Adj x v) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨v, by simp [hv, hvb, hxv], by simp [h1]⟩
        · intro u hu
          rw [Finset.mem_filter] at hu ⊢
          exact ⟨hu.1, h2 u hu.1 hu.2.1, hu.2.2⟩
      have := Finset.card_lt_card this
      omega
    by_cases hnp : ¬ (J v ∧ q v < p v)
    · -- ordinary move
      obtain ⟨a, haL, hab, haN, haE⟩ := exists_colour (L v) (hL v (hHW hv)) (f v)
        ((nb G W v).image f) (E v) (c v - 1)
        (by have := Finset.card_image_le (s := nb G W v) (f := f); unfold dg at hc5; omega)
      have haN' : ∀ u ∈ W, G.Adj v u → f u ≠ a := by
        intro u hu hvu h1
        exact haN (Finset.mem_image.mpr ⟨u, by simp [hu, hvu], h1⟩)
      obtain ⟨l, n', q', y', g', hl, hl0, hG', hb', hY', hct⟩ := ih (Function.update f v a)
        (Function.update n v (n v + 1)) q y (Function.update g v (c v - 1))
        (hfilter _ (by simpa [hvb] using hab) (by
          intro u _ hu
          by_cases h1 : u = v
          · subst h1; exact hvb
          · simpa [h1] using hu))
        (hf.update haL haN')
        (by
          intro u hu
          by_cases h1 : u = v
          · subst h1; simpa using (⟨haE, ord u hu _ _ _ hPv hnp⟩ : _ ∧ _)
          · simpa [h1] using hG u hu)
        (by
          intro u hu hub hxu
          by_cases h1 : u = v
          · subst h1; simp at hub; exact absurd (hub.trans hvb.symm) hab
          · simp [h1] at hub ⊢; exact hP u hu hub hxu)
        hY
      refine ⟨(v, a) :: l, n', q', y', g', ⟨⟨hHW hv, haL, haN'⟩, hl⟩, ?_, hG', hb', hY', ?_⟩
      · intro u hu
        rw [cnt_cons, hl0 u hu]
        have : v ≠ u := by rintro rfl; exact hu hv
        simp [this]
      · intro u hu
        rw [cnt_cons]
        have := hct u hu
        by_cases h1 : u = v
        · subst h1; simp at this ⊢; omega
        · simp [h1, Ne.symm h1] at this ⊢; omega
    · -- assisted move
      replace hnp := not_not.mp hnp
      have hpv : 0 < p v := by have := hnp.2; omega
      obtain ⟨hwH, hvw⟩ := hpar v hv hpv
      set w := par v with hw
      have hwv : w ≠ v := hvw.ne'
      obtain ⟨hcw1, hcw5⟩ := hc w hwH
      have hwn : w ∈ nb G W v := by simp [hHW hwH, hvw]
      obtain ⟨a, haL, hab, haN, haE⟩ := exists_colour (L v) (hL v (hHW hv)) (f v)
        (((nb G W v).erase w).image f) (E v) (c v)
        (by
          have := Finset.card_image_le (s := (nb G W v).erase w) (f := f)
          have h2 := Finset.card_erase_add_one hwn
          unfold dg at hc5; omega)
      have haN' : ∀ u ∈ W, G.Adj v u → u ≠ w → f u ≠ a := by
        intro u hu hvu huw h1
        exact haN (Finset.mem_image.mpr ⟨u, by simp [hu, hvu, huw], h1⟩)
      have hsumw : ∑ u ∈ H.filter (fun u => par u = w), q u + 1 ≤
          ∑ u ∈ H.filter (fun u => par u = w), Function.update q v (q v + 1) u := by
        have hm : v ∈ H.filter (fun u => par u = w) := by simp [hv, hw]
        rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm]
        have h1 : ∑ u ∈ (H.filter (fun u => par u = w)).erase v, q u ≤
          ∑ u ∈ (H.filter (fun u => par u = w)).erase v,
            Function.update q v (q v + 1) u :=
          Finset.sum_le_sum fun u _ => hn1 u
        simp only [Function.update_self]
        omega
      by_cases hwa : f w = a
      · -- the parent yields first
        obtain ⟨a₂, ha₂L, ha₂b, ha₂N, ha₂E⟩ := exists_colour (L w) (hL w (hHW hwH)) (f w)
          ((nb G W w).image f) (E w) (c w - 1)
          (by have := Finset.card_image_le (s := nb G W w) (f := f); unfold dg at hcw5; omega)
        have ha₂N' : ∀ u ∈ W, G.Adj w u → f u ≠ a₂ := by
          intro u hu hvu h1
          exact ha₂N (Finset.mem_image.mpr ⟨u, by simp [hu, hvu], h1⟩)
        have ha₂bb : a₂ ≠ b := by
          rw [← hvb]; exact (ha₂N' v (hHW hv) hvw.symm).symm
        have hf₁ := hf.update ha₂L ha₂N'
        have hv₁ : ∀ u ∈ W, G.Adj v u → Function.update f w a₂ u ≠ a := by
          intro u hu hvu
          by_cases h1 : u = w
          · rw [h1, Function.update_self, ← hwa]; exact ha₂b
          · rw [Function.update_of_ne h1]; exact haN' u hu hvu h1
        have hf₂ := hf₁.update haL hv₁
        obtain ⟨l, n', q', y', g', hl, hl0, hG', hb', hY', hct⟩ := ih
          (Function.update (Function.update f w a₂) v a)
          (Function.update n v (n v + 1)) (Function.update q v (q v + 1)) (Function.update y w (y w + 1))
          (Function.update (Function.update g w (c w - 1)) v (c v))
          (hfilter _ (by simpa [hvb] using hab) (by
            intro u _ hu
            by_cases h1 : u = v
            · subst h1; exact hvb
            · by_cases h2 : u = w
              · rw [h2, Function.update_of_ne hwv, Function.update_self] at hu
                exact absurd hu ha₂bb
              · simpa [h1, h2] using hu))
          hf₂
          (by
            intro u hu
            by_cases h1 : u = v
            · subst h1; simpa [hwv.symm] using (⟨haE, ass u hu _ _ _ hPv hnp.1 hnp.2⟩ : _ ∧ _)
            · by_cases h2 : u = w
              · rw [h2]; simpa [hwv] using (⟨ha₂E, yld w hwH _ _ _ (hG w hwH).2 (hJ v hv hpv hnp.1)⟩ : _ ∧ _)
              · simpa [h1, h2] using hG u hu)
          (by
            intro u hu hub hxu
            by_cases h1 : u = v
            · subst h1; simp at hub; exact absurd (hub.trans hvb.symm) hab
            · by_cases h2 : u = w
              · rw [h2, Function.update_of_ne hwv, Function.update_self] at hub
                exact absurd hub ha₂bb
              · simp [h1, h2] at hub ⊢; exact hP u hu hub hxu)
          (by
            intro u hu
            by_cases h2 : u = w
            · rw [h2, Function.update_self]
              have := hY w hwH
              omega
            · rw [Function.update_of_ne h2]
              exact (hY u hu).trans (sumMono _ hn1 u))
        refine ⟨(w, a₂) :: (v, a) :: l, n', q', y', g',
          ⟨⟨hHW hwH, ha₂L, ha₂N'⟩, ⟨hHW hv, haL, hv₁⟩, hl⟩, ?_, hG', hb', hY', ?_⟩
        · intro u hu
          rw [cnt_cons, cnt_cons, hl0 u hu]
          have h1 : v ≠ u := by rintro rfl; exact hu hv
          have h2 : w ≠ u := by intro h2; rw [h2] at hwH; exact hu hwH
          simp [h1, h2]
        · intro u hu
          rw [cnt_cons, cnt_cons]
          have := hct u hu
          by_cases h1 : u = v
          · subst h1; simp [hwv, hwv.symm] at this ⊢; omega
          · by_cases h2 : u = w
            · rw [h2] at this ⊢; simp [hwv, hwv.symm] at this ⊢; omega
            · simp [h1, h2, Ne.symm h1, Ne.symm h2] at this ⊢; omega
      · have hv₁ : ∀ u ∈ W, G.Adj v u → f u ≠ a := by
          intro u hu hvu
          by_cases h1 : u = w
          · rw [h1]; exact hwa
          · exact haN' u hu hvu h1
        obtain ⟨l, n', q', y', g', hl, hl0, hG', hb', hY', hct⟩ := ih (Function.update f v a)
          (Function.update n v (n v + 1)) (Function.update q v (q v + 1)) y (Function.update g v (c v))
          (hfilter _ (by simpa [hvb] using hab) (by
            intro u _ hu
            by_cases h1 : u = v
            · subst h1; exact hvb
            · simpa [h1] using hu))
          (hf.update haL hv₁)
          (by
            intro u hu
            by_cases h1 : u = v
            · subst h1; simpa using (⟨haE, ass u hu _ _ _ hPv hnp.1 hnp.2⟩ : _ ∧ _)
            · simpa [h1] using hG u hu)
          (by
            intro u hu hub hxu
            by_cases h1 : u = v
            · subst h1; simp at hub; exact absurd (hub.trans hvb.symm) hab
            · simp [h1] at hub ⊢; exact hP u hu hub hxu)
          (fun u hu => (hY u hu).trans (sumMono _ hn1 u))
        refine ⟨(v, a) :: l, n', q', y', g', ⟨⟨hHW hv, haL, hv₁⟩, hl⟩, ?_, hG', hb', hY', ?_⟩
        · intro u hu
          rw [cnt_cons, hl0 u hu]
          have : v ≠ u := by rintro rfl; exact hu hv
          simp [this]
        · intro u hu
          rw [cnt_cons]
          have := hct u hu
          by_cases h1 : u = v
          · subst h1; simp at this ⊢; omega
          · simp [h1, Ne.symm h1] at this ⊢; omega

/-- indices of the events of `v` -/
noncomputable def evT (G : SimpleGraph V) : List (V × C) → V → Finset ℕ
  | [], _ => ∅
  | (x, _) :: l, v => if G.Adj x v then insert l.length (evT G l v) else evT G l v

theorem evT_cons (x : V) (b : C) (l : List (V × C)) (v : V) :
    evT G ((x, b) :: l) v = if G.Adj x v then insert l.length (evT G l v) else evT G l v := rfl

theorem evT_lt (l : List (V × C)) (v : V) : ∀ s ∈ evT G l v, s < l.length := by
  induction l with
  | nil => simp [evT]
  | cons a l ih =>
    obtain ⟨x, b⟩ := a
    intro s hs
    rw [evT_cons] at hs
    rw [List.length_cons]
    split_ifs at hs
    · rcases Finset.mem_insert.mp hs with rfl | hs
      · omega
      · have := ih s hs; omega
    · have := ih s hs; omega

theorem evT_card (l : List (V × C)) (v : V) : (evT G l v).card = (ev G l v).length := by
  induction l with
  | nil => simp [evT, ev]
  | cons a l ih =>
    obtain ⟨x, b⟩ := a
    rw [ev_cons, evT_cons]
    split_ifs
    · rw [Finset.card_insert_of_notMem fun h => lt_irrefl _ (evT_lt l v _ h), ih,
        List.length_cons]
    · exact ih

theorem wc_evT_zero {l : List (V × C)} {v : V} {lo hi : ℕ} (h : l.length ≤ lo) :
    wc (evT G l v) lo hi = 0 := by
  unfold wc
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs h1
  have := evT_lt l v s hs
  omega

theorem wc_evT_cons (x : V) (b : C) (l : List (V × C)) (v : V) (lo hi : ℕ) :
    wc (evT G ((x, b) :: l) v) lo hi ≤ wc (evT G l v) lo hi +
      (if lo ≤ l.length ∧ l.length < hi then 1 else 0) := by
  rw [evT_cons]; unfold wc
  by_cases h : G.Adj x v
  · rw [ite_eq_left h, Finset.filter_insert]
    split_ifs
    · exact Finset.card_insert_le _ _
    · exact le_rfl
  · rw [ite_eq_right h]; omega

/-- The online extension of a whole sequence, with windows. -/
theorem extendW_aux {W H : Finset V} (hHW : H ⊆ W) (hL : ∀ v ∈ W, 6 ≤ (L v).card)
    (c p lo hi : V → ℕ) (par : V → V)
    (hc : ∀ v ∈ H, 1 ≤ c v ∧ dg G W v + c v = 5)
    (hpar : ∀ v ∈ H, 0 < p v → par v ∈ H ∧ G.Adj v (par v))
    (hwin : ∀ v ∈ H, 0 < p v → 0 < p (par v) → hi v ≤ lo (par v) ∨ hi (par v) ≤ lo v) :
    ∀ (l : List (V × C)) (f f₀ : V → C) (n q y g h : V → ℕ),
      Valid G L (W \ H) f₀ l → (∀ v, v ∉ H → f v = f₀ v) → Proper G L W f →
      (∀ v ∈ H, f v ∉ (ev G l v).take (g v) ∧ Num (c v) (p v) (lo v) (hi v) l.length
        (wc (evT G l v) (lo v) (hi v)) (n v) (q v) (g v) (h v)) →
      (∀ v ∈ H, y v ≤ ∑ u ∈ H.filter (fun u => par u = v), q u) →
      ∃ (l' : List (V × C)) (n' q' y' g' : V → ℕ), Valid G L W f l' ∧
        (∀ v, v ∉ H → cnt v l' = cnt v l ∧ run f l' v = run f₀ l v) ∧
        (∀ v ∈ H, Num (c v) (p v) (lo v) (hi v) 0 0 (n' v) (q' v) (g' v)
          (h v + (ev G l v).length)) ∧
        (∀ v ∈ H, y' v ≤ ∑ u ∈ H.filter (fun u => par u = v), q' u) ∧
        (∀ v ∈ H, cnt v l' + n v + y v = n' v + y' v) := by
  intro l
  induction l with
  | nil =>
    intro f f₀ n q y g h _ hff hf hG hY
    exact ⟨[], n, q, y, g, trivial, fun v hv => ⟨rfl, hff v hv⟩,
      fun v hv => by simpa [ev, evT, wc] using (hG v hv).2, hY, fun v _ => by simp⟩
  | cons a l ih =>
    obtain ⟨x, b⟩ := a
    intro f f₀ n q y g h hl hff hf hG hY
    obtain ⟨⟨hxW, hbL, hbN⟩, hl⟩ := hl
    rw [Finset.mem_sdiff] at hxW
    let h₁ : V → ℕ := fun v => if G.Adj x v then h v + 1 else h v
    let g₁ : V → ℕ := fun v => if G.Adj x v then g v - 1 else g v
    let R : V → ℕ := fun v => wc (evT G l v) (lo v) (hi v)
    have hRR : ∀ v, wc (evT G ((x, b) :: l) v) (lo v) (hi v) ≤ R v +
        (if lo v ≤ l.length ∧ l.length < hi v then 1 else 0) := fun v => wc_evT_cons x b l v _ _
    have hR0 : ∀ v, l.length ≤ lo v → R v = 0 := fun v hv => wc_evT_zero hv
    have hc5 : ∀ v ∈ H, 1 ≤ c v ∧ c v ≤ 5 := fun v hv => by have := hc v hv; omega
    obtain ⟨l₁, n₁, q₁, y₁, g₂, hl₁, hl0, hG₁, hb₁, hY₁, hct₁⟩ :=
      clearW hHW hL c p par (ev G l) x b (fun v => InW (p v) (lo v) (hi v) l.length)
        (fun v n q g => Num (c v) (p v) (lo v) (hi v) l.length (R v) n q g (h₁ v))
        (fun v n q g => Due (c v) (p v) (lo v) (hi v) l.length (R v) n q g (h₁ v)) hc hpar
        (by
          intro v hv hpv h1 h2
          unfold InW at h1 h2
          have := hwin v hv hpv h2.1
          omega)
        (fun v hv n q g hP hn => Num.ordinary (hc5 v hv).1 (hc5 v hv).2 hP (hR0 v) hn)
        (fun v hv n q g hP hJ hn => Num.assisted (hc5 v hv).1 (hc5 v hv).2 hP hJ hn)
        (fun v hv n q g hP hJ => Num.yield (hc5 v hv).1 (hc5 v hv).2
          (fun h => hR0 v h.le) hP hJ)
        _ f n q y g₁ le_rfl hf
        (by
          intro v hv
          have h1 := hG v hv
          have h2 := hRR v
          rw [ev_cons] at h1
          by_cases hx : G.Adj x v
          · simp only [hx, ite_true, h₁, g₁] at h1 ⊢
            refine ⟨?_, Num.advance (hc5 v hv).1 (hc5 v hv).2 h2 h1.2⟩
            have h3 := h1.1
            cases hg : g v with
            | zero => simp
            | succ m => rw [hg] at h3; simp at h3 ⊢; exact h3.2
          · simp only [hx, ite_false, h₁, g₁] at h1 ⊢
            refine ⟨h1.1, ?_⟩
            have h3 := h1.2
            rw [evT_cons, ite_eq_right hx] at h3
            exact h3.skip)
        (by
          intro v hv hvb hx
          have h1 := hG v hv
          rw [ev_cons, hvb] at h1
          simp only [hx, ite_true, h₁, g₁] at h1 ⊢
          have hg : g v = 0 := by
            cases hg : g v with
            | zero => rfl
            | succ m => rw [hg] at h1; simp at h1
          rw [hg] at h1 ⊢
          exact ⟨rfl, by omega, _, hRR v, h1.2⟩)
        hY
    have hxb : ∀ u ∈ W, G.Adj x u → run f l₁ u ≠ b := by
      intro u hu hxu
      by_cases huH : u ∈ H
      · exact hb₁ u huH hxu
      · rw [run_eq_of_cnt (hl0 u huH), hff u huH]
        exact hbN u (by simp [hu, huH]) hxu
    have hf₁ := (hl₁.proper hf).update hbL hxb
    obtain ⟨l₂, n₂, q₂, y₂, g₃, hl₂, hr₂, hG₂, hY₂, hct₂⟩ :=
      ih (Function.update (run f l₁) x b) (Function.update f₀ x b) n₁ q₁ y₁ g₂ h₁ hl
        (by
          intro v hv
          by_cases hx : v = x
          · simp [hx]
          · simp [hx, run_eq_of_cnt (hl0 v hv), hff v hv])
        hf₁
        (by
          intro v hv
          have hx : v ≠ x := by rintro rfl; exact hxW.2 hv
          rw [Function.update_of_ne hx]; exact hG₁ v hv)
        hY₁
    have hrun : run f (l₁ ++ (x, b) :: l₂) = run (Function.update (run f l₁) x b) l₂ := by
      rw [run_append]; rfl
    refine ⟨l₁ ++ (x, b) :: l₂, n₂, q₂, y₂, g₃, valid_append hl₁ ⟨⟨hxW.1, hbL, hxb⟩, hl₂⟩,
      ?_, ?_, hY₂, ?_⟩
    · intro v hv
      rw [cnt_append, cnt_cons, cnt_cons, hl0 v hv, (hr₂ v hv).1, hrun, (hr₂ v hv).2]
      exact ⟨by omega, rfl⟩
    · intro v hv
      rw [ev_cons]
      have := hG₂ v hv
      by_cases hx : G.Adj x v
      · simp only [hx, ite_true, h₁, List.length_cons] at this ⊢
        rwa [show h v + ((ev G l v).length + 1) = h v + 1 + (ev G l v).length by omega]
      · simpa only [hx, ite_false, h₁] using this
    · intro v hv
      have hx : x ≠ v := by rintro rfl; exact hxW.2 hv
      have h1 := hct₁ v hv
      have h2 := hct₂ v hv
      rw [cnt_append, cnt_cons]; simp only [hx, ite_false]
      omega

/-- **Lemma A** (windowed extension). `M = |E_v|` is the actual number of events, `c = 5 - d(v)`.
The bound `n ≤ (M - p)/c + 1` reads `c * n + p ≤ M + c`. -/
theorem extensionW {W H : Finset V} (hHW : H ⊆ W) (hL : ∀ v ∈ W, 6 ≤ (L v).card)
    (p lo hi : V → ℕ) (par : V → V)
    (hd : ∀ v ∈ H, dg G W v ≤ 4)
    (hpar : ∀ v ∈ H, 0 < p v → par v ∈ H ∧ G.Adj v (par v))
    (hwin : ∀ v ∈ H, 0 < p v → 0 < p (par v) → hi v ≤ lo (par v) ∨ hi (par v) ≤ lo v)
    {α : V → C} {l : List (V × C)} (hα : Proper G L W α) (hl : Valid G L (W \ H) α l)
    (hev : ∀ v ∈ H, 0 < p v → (5 - dg G W v + 1) * p v + (5 - dg G W v) ≤
      wc (evT G l v) (lo v) (hi v)) :
    ∃ l' : List (V × C), Valid G L W α l' ∧
      (∀ v, v ∉ H → cnt v l' = cnt v l ∧ run α l' v = run α l v) ∧
      ∀ v ∈ H, ∃ n, cnt v l' ≤ n + ∑ u ∈ H.filter (fun u => par u = v), p u ∧
        (5 - dg G W v) * n + p v ≤ (ev G l v).length + (5 - dg G W v) ∧
        (p v = 0 → (5 - dg G W v) * n + 1 ≤ (ev G l v).length + (5 - dg G W v)) := by
  obtain ⟨l', n, q, y, g, hl', hr, hG, hY, hct⟩ := extendW_aux hHW hL (fun v => 5 - dg G W v)
    p lo hi par (fun v hv => by have := hd v hv; omega) hpar hwin l α α (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) hl (fun _ _ => rfl) hα
    (fun v hv => ⟨by simp, by
      have h1 := hd v hv
      have h2 := hev v hv
      refine ⟨Nat.zero_le _, Or.inl ⟨rfl, by omega, by simp, ?_⟩⟩
      rcases Nat.eq_zero_or_pos (p v) with h | h
      · exact Or.inl h
      · exact Or.inr (h2 h)⟩) (fun v _ => by simp)
  refine ⟨l', hl', hr, fun v hv => ⟨n v, ?_, ?_⟩⟩
  · have h1 := hct v hv
    have h2 := (hY v hv).trans (Finset.sum_le_sum fun u hu =>
      (hG u (Finset.mem_filter.mp hu).1).1)
    omega
  · have h1 := (hG v hv).final (by have := hd v hv; omega) (by omega)
    simpa using h1

end ColourFormal

#print axioms ColourFormal.Num
#print axioms ColourFormal.InW
#print axioms ColourFormal.Due
#print axioms ColourFormal.Num.skip
#print axioms ColourFormal.Num.advance
#print axioms ColourFormal.Num.ordinary
#print axioms ColourFormal.Num.assisted
#print axioms ColourFormal.Num.yield
#print axioms ColourFormal.Num.final
#print axioms ColourFormal.clearW
#print axioms ColourFormal.evT
#print axioms ColourFormal.evT_cons
#print axioms ColourFormal.evT_lt
#print axioms ColourFormal.evT_card
#print axioms ColourFormal.wc_evT_zero
#print axioms ColourFormal.wc_evT_cons
#print axioms ColourFormal.extendW_aux
#print axioms ColourFormal.extensionW
