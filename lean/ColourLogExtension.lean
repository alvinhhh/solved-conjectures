import ColourLogBasic

/-! Lemma 1: the generalized extension lemma. -/
namespace ColourFormal
open Classical

variable {V C : Type*} {G : SimpleGraph V} {L : V → Finset C}

/-- Bookkeeping invariant for a vertex: `E` = colours of the future events, `a` = its colour,
`n` = regular moves so far, `y` = yields so far, `h` = events so far, `g` = free look-ahead. -/
def Good (E : List C) (a : C) (c p n y h g : ℕ) : Prop :=
  a ∉ E.take g ∧ (n = 0 ∨ c * n + min n p ≤ h + g + y) ∧
    (g + 1 ≤ c ∨ (n ≤ p ∧ g ≤ c)) ∧ n ≤ h

/-- Extra information while a regular move is due. -/
def Pend (c p n y h g : ℕ) : Prop :=
  (n = 0 ∨ c * n + min n p + 1 ≤ h + y) ∧ n + 1 ≤ h ∧ g = 0

theorem Good.ordinary {E : List C} {a' : C} {c p n y h g : ℕ}
    (hp : Pend c p n y h g) (hc : 1 ≤ c) (hn : p ≤ n) (ha : a' ∉ E.take (c - 1)) :
    Good E a' c p (n + 1) y h (c - 1) := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨ha, Or.inr ?_, Or.inl (by omega), h2⟩
  rw [min_eq_right (by omega), Nat.mul_add]
  rcases h1 with h1 | h1
  · subst h1; simp; omega
  · rw [min_eq_right hn] at h1; omega

theorem Good.assisted {E : List C} {a' : C} {c p n y h g : ℕ}
    (hp : Pend c p n y h g) (hn : n < p) (ha : a' ∉ E.take c) :
    Good E a' c p (n + 1) y h c := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨ha, Or.inr ?_, Or.inr ⟨hn, le_rfl⟩, h2⟩
  rw [min_eq_left (by omega), Nat.mul_add]
  rcases h1 with h1 | h1
  · subst h1; simp; omega
  · rw [min_eq_left hn.le] at h1; omega

theorem Good.yield {E : List C} {a a' : C} {c p n y h g : ℕ}
    (hp : Good E a c p n y h g) (hc : 1 ≤ c) (ha : a' ∉ E.take (c - 1)) :
    Good E a' c p n (y + 1) h (c - 1) := by
  obtain ⟨h0, h1, h2, h3⟩ := hp
  refine ⟨ha, ?_, Or.inl (by omega), h3⟩
  rcases h1 with h1 | h1
  · exact Or.inl h1
  · right; omega

theorem Good.advance {E : List C} {a b : C} {c p n y h g : ℕ}
    (hp : Good (b :: E) a c p n y h g) : Good E a c p n y (h + 1) (g - 1) := by
  obtain ⟨h0, h1, h2, h3⟩ := hp
  refine ⟨?_, by omega, by omega, by omega⟩
  cases g with
  | zero => simp
  | succ g => simp at h0 ⊢; exact h0.2

theorem Good.pend {E : List C} {b : C} {c p n y h g : ℕ}
    (hp : Good (b :: E) b c p n y h g) : Pend c p n y (h + 1) (g - 1) := by
  obtain ⟨h0, h1, h2, h3⟩ := hp
  have hg : g = 0 := by
    cases g with
    | zero => rfl
    | succ g => simp at h0
  subst hg
  exact ⟨by omega, by omega, rfl⟩

theorem exists_colour (S : Finset C) (hS : 6 ≤ S.card) (a : C) (T : Finset C) (E : List C)
    (j : ℕ) (h : T.card + j ≤ 4) :
    ∃ c ∈ S, c ≠ a ∧ c ∉ T ∧ c ∉ E.take j := by
  have h1 : (insert a (T ∪ (E.take j).toFinset)).card < S.card := by
    have h2 := Finset.card_insert_le a (T ∪ (E.take j).toFinset)
    have h3 := Finset.card_union_le T (E.take j).toFinset
    have h4 := (E.take j).toFinset_card_le
    have h5 := List.length_take_le j E
    omega
  obtain ⟨c, hc, hc'⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
  simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset, not_or] at hc'
  exact ⟨c, hc, hc'.1, hc'.2.1, hc'.2.2⟩

/-- Clearing colour `b` from the `H`-neighbours of `x`. -/
theorem clear {W H : Finset V} (hHW : H ⊆ W) (hL : ∀ v ∈ W, 6 ≤ (L v).card)
    (c p h : V → ℕ) (par : V → V) (E : V → List C) (x : V) (b : C)
    (hc : ∀ v ∈ H, 1 ≤ c v ∧ dg G W v + c v = 5)
    (hpar : ∀ v ∈ H, 0 < p v → par v ∈ H ∧ G.Adj v (par v)) :
    ∀ (N : ℕ) (f : V → C) (n y g : V → ℕ),
      (H.filter (fun v => f v = b ∧ G.Adj x v)).card ≤ N → Proper G L W f →
      (∀ v ∈ H, Good (E v) (f v) (c v) (p v) (n v) (y v) (h v) (g v)) →
      (∀ v ∈ H, f v = b → G.Adj x v → Pend (c v) (p v) (n v) (y v) (h v) (g v)) →
      (∀ v ∈ H, y v ≤ ∑ u ∈ H.filter (fun u => par u = v), min (n u) (p u)) →
      ∃ (l : List (V × C)) (n' y' g' : V → ℕ), Valid G L W f l ∧ (∀ v, v ∉ H → cnt v l = 0) ∧
        (∀ v ∈ H, Good (E v) (run f l v) (c v) (p v) (n' v) (y' v) (h v) (g' v)) ∧
        (∀ v ∈ H, G.Adj x v → run f l v ≠ b) ∧
        (∀ v ∈ H, y' v ≤ ∑ u ∈ H.filter (fun u => par u = v), min (n' u) (p u)) ∧
        (∀ v ∈ H, cnt v l + n v + y v = n' v + y' v) := by
  intro N
  induction N with
  | zero =>
    intro f n y g hN hf hG hP hY
    refine ⟨[], n, y, g, trivial, fun _ _ => rfl, hG, ?_, hY, fun v _ => by simp⟩
    intro v hv hxv hb
    have : v ∈ H.filter (fun v => f v = b ∧ G.Adj x v) := by simp [hv, hxv]; exact hb
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hN)] at this
    simp at this
  | succ N ih =>
    intro f n y g hN hf hG hP hY
    by_cases hex : ∃ v ∈ H, f v = b ∧ G.Adj x v
    swap
    · push Not at hex
      exact ⟨[], n, y, g, trivial, fun _ _ => rfl, hG, fun v hv hx hb => hex v hv hb hx, hY,
        fun v _ => by simp⟩
    obtain ⟨v, hv, hvb, hxv⟩ := hex
    have hPv := hP v hv hvb hxv
    obtain ⟨hc1, hc5⟩ := hc v hv
    -- generic facts about one move
    have sumMono : ∀ (n1 : V → ℕ), (∀ u, n u ≤ n1 u) → ∀ w,
        ∑ u ∈ H.filter (fun u => par u = w), min (n u) (p u) ≤
        ∑ u ∈ H.filter (fun u => par u = w), min (n1 u) (p u) := by
      intro n1 h1 w
      exact Finset.sum_le_sum fun u _ => min_le_min_right _ (h1 u)
    have hn1 : ∀ u, n u ≤ Function.update n v (n v + 1) u := by
      intro u; by_cases hu : u = v
      · subst hu; simp
      · simp [hu]
    have hfilter : ∀ f' : V → C, f' v ≠ b → (∀ u ∈ H, f' u = b → f u = b) →
        (H.filter (fun v => f' v = b ∧ G.Adj x v)).card ≤ N := by
      intro f' h1 h2
      have : H.filter (fun v => f' v = b ∧ G.Adj x v) ⊂ H.filter (fun v => f v = b ∧ G.Adj x v) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨v, by simp [hv, hvb, hxv], by simp [h1]⟩
        · intro u hu
          rw [Finset.mem_filter] at hu ⊢
          exact ⟨hu.1, h2 u hu.1 hu.2.1, hu.2.2⟩
      have := Finset.card_lt_card this
      omega
    by_cases hnp : p v ≤ n v
    · -- ordinary move
      obtain ⟨a, haL, hab, haN, haE⟩ := exists_colour (L v) (hL v (hHW hv)) (f v)
        ((nb G W v).image f) (E v) (c v - 1)
        (by have := Finset.card_image_le (s := nb G W v) (f := f); unfold dg at hc5; omega)
      have haN' : ∀ u ∈ W, G.Adj v u → f u ≠ a := by
        intro u hu hvu h1
        exact haN (Finset.mem_image.mpr ⟨u, by simp [hu, hvu], h1⟩)
      obtain ⟨l, n', y', g', hl, hl0, hG', hb', hY', hct⟩ := ih (Function.update f v a)
        (Function.update n v (n v + 1)) y (Function.update g v (c v - 1))
        (hfilter _ (by simpa [hvb] using hab) (by
          intro u _ hu
          by_cases h1 : u = v
          · subst h1; exact hvb
          · simpa [h1] using hu))
        (hf.update haL haN')
        (by
          intro u hu
          by_cases h1 : u = v
          · subst h1; simpa using Good.ordinary hPv hc1 hnp haE
          · simpa [h1] using hG u hu)
        (by
          intro u hu hub hxu
          by_cases h1 : u = v
          · subst h1; simp at hub; exact absurd (hub.trans hvb.symm) hab
          · simp [h1] at hub ⊢; exact hP u hu hub hxu)
        (fun u hu => (hY u hu).trans (sumMono _ hn1 u))
      refine ⟨(v, a) :: l, n', y', g', ⟨⟨hHW hv, haL, haN'⟩, hl⟩, ?_, hG', hb', hY', ?_⟩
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
      push Not at hnp
      obtain ⟨hwH, hvw⟩ := hpar v hv (by omega)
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
      have hsumw : ∑ u ∈ H.filter (fun u => par u = w), min (n u) (p u) + 1 ≤
          ∑ u ∈ H.filter (fun u => par u = w), min (Function.update n v (n v + 1) u) (p u) := by
        have hm : v ∈ H.filter (fun u => par u = w) := by simp [hv, hw]
        rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm]
        have h1 : ∑ u ∈ (H.filter (fun u => par u = w)).erase v, min (n u) (p u) ≤
          ∑ u ∈ (H.filter (fun u => par u = w)).erase v,
            min (Function.update n v (n v + 1) u) (p u) :=
          Finset.sum_le_sum fun u _ => min_le_min_right _ (hn1 u)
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
        obtain ⟨l, n', y', g', hl, hl0, hG', hb', hY', hct⟩ := ih
          (Function.update (Function.update f w a₂) v a)
          (Function.update n v (n v + 1)) (Function.update y w (y w + 1))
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
            · subst h1; simpa [hwv.symm] using Good.assisted hPv hnp haE
            · by_cases h2 : u = w
              · rw [h2]; simpa [hwv] using (hG w hwH).yield hcw1 ha₂E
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
        refine ⟨(w, a₂) :: (v, a) :: l, n', y', g',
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
        obtain ⟨l, n', y', g', hl, hl0, hG', hb', hY', hct⟩ := ih (Function.update f v a)
          (Function.update n v (n v + 1)) y (Function.update g v (c v))
          (hfilter _ (by simpa [hvb] using hab) (by
            intro u _ hu
            by_cases h1 : u = v
            · subst h1; exact hvb
            · simpa [h1] using hu))
          (hf.update haL hv₁)
          (by
            intro u hu
            by_cases h1 : u = v
            · subst h1; simpa using Good.assisted hPv hnp haE
            · simpa [h1] using hG u hu)
          (by
            intro u hu hub hxu
            by_cases h1 : u = v
            · subst h1; simp at hub; exact absurd (hub.trans hvb.symm) hab
            · simp [h1] at hub ⊢; exact hP u hu hub hxu)
          (fun u hu => (hY u hu).trans (sumMono _ hn1 u))
        refine ⟨(v, a) :: l, n', y', g', ⟨⟨hHW hv, haL, hv₁⟩, hl⟩, ?_, hG', hb', hY', ?_⟩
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

/-- Colours assigned by the events of `v` in `l`. -/
noncomputable def ev (G : SimpleGraph V) (l : List (V × C)) (v : V) : List C :=
  (l.filter (fun q => decide (G.Adj q.1 v))).map Prod.snd

theorem ev_cons (x : V) (b : C) (l : List (V × C)) (v : V) :
    ev G ((x, b) :: l) v = if G.Adj x v then b :: ev G l v else ev G l v := by
  unfold ev
  by_cases h : G.Adj x v <;> simp [h]

/-- The online extension of a whole sequence. -/
theorem extend_aux {W H : Finset V} (hHW : H ⊆ W) (hL : ∀ v ∈ W, 6 ≤ (L v).card)
    (c p : V → ℕ) (par : V → V)
    (hc : ∀ v ∈ H, 1 ≤ c v ∧ dg G W v + c v = 5)
    (hpar : ∀ v ∈ H, 0 < p v → par v ∈ H ∧ G.Adj v (par v)) :
    ∀ (l : List (V × C)) (f f₀ : V → C) (n y g h : V → ℕ),
      Valid G L (W \ H) f₀ l → (∀ v, v ∉ H → f v = f₀ v) → Proper G L W f →
      (∀ v ∈ H, Good (ev G l v) (f v) (c v) (p v) (n v) (y v) (h v) (g v)) →
      (∀ v ∈ H, y v ≤ ∑ u ∈ H.filter (fun u => par u = v), min (n u) (p u)) →
      ∃ (l' : List (V × C)) (n' y' g' : V → ℕ), Valid G L W f l' ∧
        (∀ v, v ∉ H → cnt v l' = cnt v l ∧ run f l' v = run f₀ l v) ∧
        (∀ v ∈ H, Good [] (run f l' v) (c v) (p v) (n' v) (y' v)
          (h v + (ev G l v).length) (g' v)) ∧
        (∀ v ∈ H, y' v ≤ ∑ u ∈ H.filter (fun u => par u = v), min (n' u) (p u)) ∧
        (∀ v ∈ H, cnt v l' + n v + y v = n' v + y' v) := by
  intro l
  induction l with
  | nil =>
    intro f f₀ n y g h _ hff hf hG hY
    exact ⟨[], n, y, g, trivial, fun v hv => ⟨rfl, hff v hv⟩, by simpa [ev, run] using hG, hY,
      fun v _ => by simp⟩
  | cons q l ih =>
    obtain ⟨x, b⟩ := q
    intro f f₀ n y g h hl hff hf hG hY
    obtain ⟨⟨hxW, hbL, hbN⟩, hl⟩ := hl
    rw [Finset.mem_sdiff] at hxW
    let h₁ : V → ℕ := fun v => if G.Adj x v then h v + 1 else h v
    let g₁ : V → ℕ := fun v => if G.Adj x v then g v - 1 else g v
    obtain ⟨l₁, n₁, y₁, g₂, hl₁, hl0, hG₁, hb₁, hY₁, hct₁⟩ :=
      clear hHW hL c p h₁ par (ev G l) x b hc hpar _ f n y g₁ le_rfl hf
        (by
          intro v hv
          have := hG v hv
          rw [ev_cons] at this
          by_cases hx : G.Adj x v
          · simp only [hx, ite_true, h₁, g₁] at this ⊢; exact this.advance
          · simp only [hx, ite_false, h₁, g₁] at this ⊢; exact this)
        (by
          intro v hv hvb hx
          have := hG v hv
          rw [ev_cons, hvb] at this
          simp only [hx, ite_true, h₁, g₁] at this ⊢
          exact this.pend)
        hY
    have hxb : ∀ u ∈ W, G.Adj x u → run f l₁ u ≠ b := by
      intro u hu hxu
      by_cases huH : u ∈ H
      · exact hb₁ u huH hxu
      · rw [run_eq_of_cnt (hl0 u huH), hff u huH]
        exact hbN u (by simp [hu, huH]) hxu
    have hf₁ := (hl₁.proper hf).update hbL hxb
    obtain ⟨l₂, n₂, y₂, g₃, hl₂, hr₂, hG₂, hY₂, hct₂⟩ :=
      ih (Function.update (run f l₁) x b) (Function.update f₀ x b) n₁ y₁ g₂ h₁ hl
        (by
          intro v hv
          by_cases hx : v = x
          · simp [hx]
          · simp [hx, run_eq_of_cnt (hl0 v hv), hff v hv])
        hf₁
        (by
          intro v hv
          have hx : v ≠ x := by rintro rfl; exact hxW.2 hv
          simpa [hx] using hG₁ v hv)
        hY₁
    have hrun : run f (l₁ ++ (x, b) :: l₂) = run (Function.update (run f l₁) x b) l₂ := by
      rw [run_append]; rfl
    refine ⟨l₁ ++ (x, b) :: l₂, n₂, y₂, g₃, valid_append hl₁ ⟨⟨hxW.1, hbL, hxb⟩, hl₂⟩,
      ?_, ?_, hY₂, ?_⟩
    · intro v hv
      rw [cnt_append, cnt_cons, cnt_cons, hl0 v hv, (hr₂ v hv).1, hrun, (hr₂ v hv).2]
      exact ⟨by omega, rfl⟩
    · intro v hv
      rw [hrun, ev_cons]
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

/-- **Lemma 1** (generalized extension lemma), with `m v` the exact number of events.
The bound `n ≤ ⌈(m - p + Y)/c⌉` is stated as `c * n + p + 1 ≤ m + Y + c`. -/
theorem extension {W H : Finset V} (hHW : H ⊆ W) (hL : ∀ v ∈ W, 6 ≤ (L v).card)
    (p m : V → ℕ) (par : V → V)
    (hd : ∀ v ∈ H, dg G W v ≤ 4)
    (hpar : ∀ v ∈ H, 0 < p v → par v ∈ H ∧ G.Adj v (par v))
    {α : V → C} {l : List (V × C)} (hα : Proper G L W α) (hl : Valid G L (W \ H) α l)
    (hm : ∀ v ∈ H, (ev G l v).length ≤ m v)
    (hp : ∀ v ∈ H, (5 - dg G W v + 1) * p v ≤ m v) :
    ∃ l' : List (V × C), Valid G L W α l' ∧
      (∀ v, v ∉ H → cnt v l' = cnt v l ∧ run α l' v = run α l v) ∧
      ∀ v ∈ H, ∃ n, cnt v l' ≤ n + ∑ u ∈ H.filter (fun u => par u = v), p u ∧
        (5 - dg G W v) * n + p v + 1 ≤
          m v + ∑ u ∈ H.filter (fun u => par u = v), p u + (5 - dg G W v) ∧
        (m v = 0 → n = 0) := by
  obtain ⟨l', n, y, g, hl', hr, hG, hY, hct⟩ := extend_aux hHW hL (fun v => 5 - dg G W v) p par
    (fun v hv => by have := hd v hv; omega) hpar l α α (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) hl (fun _ _ => rfl) hα
    (fun v _ => ⟨by simp, Or.inl rfl, by have := hd v ‹_›; omega, le_rfl⟩) (fun v _ => by simp)
  refine ⟨l', hl', hr, fun v hv => ⟨n v, ?_, ?_, ?_⟩⟩
  · have h1 := hct v hv
    have h2 := (hY v hv).trans (Finset.sum_le_sum fun u _ => min_le_right (n u) (p u))
    omega
  · have h2 := (hY v hv).trans (Finset.sum_le_sum fun u _ => min_le_right (n u) (p u))
    obtain ⟨-, h3, h4, h5⟩ := hG v hv
    have h6 := hm v hv
    have h7 := hp v hv
    have h8 := hd v hv
    simp only [Nat.zero_add] at h3 h4 h5
    by_cases hnp : n v ≤ p v
    · have h9 : (5 - dg G W v) * n v ≤ (5 - dg G W v) * p v := Nat.mul_le_mul_left _ hnp
      rw [Nat.add_mul] at h7
      omega
    · rw [min_eq_right (by omega)] at h3
      omega
  · intro h0
    have h5 := (hG v hv).2.2.2
    have h6 := hm v hv
    omega

end ColourFormal

#print axioms ColourFormal.Good
#print axioms ColourFormal.Pend
#print axioms ColourFormal.Good.ordinary
#print axioms ColourFormal.Good.assisted
#print axioms ColourFormal.Good.yield
#print axioms ColourFormal.Good.advance
#print axioms ColourFormal.Good.pend
#print axioms ColourFormal.exists_colour
#print axioms ColourFormal.clear
#print axioms ColourFormal.ev
#print axioms ColourFormal.ev_cons
#print axioms ColourFormal.extend_aux
#print axioms ColourFormal.extension
