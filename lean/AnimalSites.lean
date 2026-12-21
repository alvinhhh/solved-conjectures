import AnimalOrder

/-! Support edges and the uniquely determined horizontal coordinates of a row word. -/

namespace DirectedAnimals.Acute

open List
open scoped Classical

def origin : Site := (0,0)
def lag (y z : ℤ) : ℕ := if y = z then 2 else 1
def supports (a b : Site) : Prop := near a.2 b.2 ∧ b.1 = a.1 + lag a.2 b.2

def supported (A : Shape) (p : Site) : Prop :=
  p = origin ∨ ∃ a ∈ A, supports a p

def earlier (A : Shape) (p : Site) (y : ℤ) : ℕ :=
  (A.filter (fun a => a.2 = y ∧ a.1 < p.1)).card

/-- Finite triangular animal, with two earlier neighbors for every off-axis site. -/
structure Animal (A : Shape) : Prop where
  root : origin ∈ A
  grid : ∀ p ∈ A, parity p
  grow : ∀ p ∈ A, supported A p
  rule : ∀ p ∈ A, p.2 = 0 ∨ 2 ≤ earlier A p (p.2-1) + earlier A p (p.2+1)

structure Pile (l : List Site) : Prop where
  order : ordered l
  grid : ∀ p ∈ l, parity p
  grow : ∀ p ∈ l, supported l.toFinset p

def permit (p : List ℤ) (y : ℤ) : Prop :=
  y = 0 ∨ 2 ≤ p.count (y-1) + p.count (y+1)

def access (p : List ℤ) : List ℤ → Prop
  | [] => True
  | y :: t => permit p y ∧ access (y::p) t

variable {A : Shape} {l r : List Site} {p q a : Site} {y : ℤ} {t w : List ℤ}

theorem supports.lt (h : supports a p) : a.1 < p.1 := by
  obtain ⟨_,e⟩ := h
  unfold lag at e
  split at e <;> omega

theorem supports.parity_of (h : supports a p) (ha : parity a) : parity p := by
  obtain ⟨hn,e⟩ := h
  unfold near at hn
  unfold parity at *
  unfold lag at e
  split at e <;> omega

theorem long_enough (ha : parity a) (hp : parity p) (h : a.1 < p.1) :
    a.1 + lag a.2 p.2 ≤ p.1 := by
  unfold parity at ha hp
  unfold lag
  split <;> omega

theorem supported_init (g : ∀ a ∈ A, supported A a) : fits A 0 := by
  intro b hb
  rcases g b hb.1 with he|⟨a,ha,s⟩
  · subst b
    unfold can origin
    decide
  · have t := s.lt
    have e : a ≠ b := by rintro rfl; omega
    exact False.elim (Nat.lt_asymm t (hb.2 a ha e s.1.symm))

theorem Animal.init (g : Animal A) : fits A 0 := supported_init g.grow

theorem Pile.init (h : Pile (p::l)) : p = origin := by
  rcases h.grow p (by simp) with he|⟨a,ha,s⟩
  · exact he
  · have t := s.lt
    have e : a ≠ p := by rintro rfl; omega
    exact False.elim (Nat.lt_asymm t (h.order.head.2 a ha e s.1.symm))

theorem access_append (t w u : List ℤ) :
    access t (w++u) ↔ access t w ∧ access (w.reverse++t) u := by
  induction w generalizing t with
  | nil => simp [access]
  | cons y w ih =>
    rw [cons_append,access,access,ih,reverse_cons,append_assoc,singleton_append,and_assoc]

theorem access_snoc (t : List ℤ) (y : ℤ) :
    access [] (t++[y]) ↔ access [] t ∧ permit t.reverse y := by
  rw [access_append]
  simp [access]

theorem Pile.left (h : Pile (l++r)) : Pile l := by
  obtain ⟨a,_,e⟩ := pairwise_append.mp h.order
  refine ⟨a,fun p u => h.grid p (mem_append_left _ u),?_⟩
  intro p hp
  rcases h.grow p (mem_append_left _ hp) with d|⟨b,hb,s⟩
  · exact .inl d
  rcases mem_append.mp (mem_toFinset.mp hb) with v|v
  · exact .inr ⟨b,mem_toFinset.mpr v,s⟩
  exact False.elim (Nat.lt_asymm s.lt (e p hp b v s.1.symm))

theorem Pile.add (h : Pile l) (hp : parity p) (g : supported l.toFinset p)
    (e : ∀ q ∈ l, conflict q p) : Pile (l++[p]) := by
  refine ⟨pairwise_append.mpr ⟨h.order,by simp,?_⟩,?_,?_⟩
  · simpa using e
  · intro q u
    rcases mem_append.mp u with v|v
    · exact h.grid q v
    · obtain rfl := mem_singleton.mp v
      exact hp
  · intro q u
    have a : supported l.toFinset q := by
      rcases mem_append.mp u with v|v
      · exact h.grow q v
      · obtain rfl := mem_singleton.mp v
        exact g
    rcases a with he|⟨b,hb,s⟩
    · exact .inl he
    · exact .inr ⟨b,mem_toFinset.mpr (mem_append_left _ (mem_toFinset.mp hb)),s⟩

theorem Pile.last_le (h : Pile (l++[p])) (g : Pile (l++[q])) (eq : p.2 = q.2) :
    p.1 ≤ q.1 := by
  rcases h.grow p (by simp) with he|⟨b,hb,s⟩
  · subst p
    exact Nat.zero_le _
  have u : b ∈ l := by
    rcases mem_append.mp (mem_toFinset.mp hb) with v|v
    · exact v
    · obtain rfl := mem_singleton.mp v
      exact False.elim (Nat.lt_irrefl _ s.lt)
  have gt := (pairwise_append.mp g.order).2.2 b u q (by simp) (eq ▸ s.1)
  rw [s.2,eq]
  exact long_enough (g.grid b (mem_append_left _ u)) (g.grid q (by simp)) gt

theorem Pile.unique (h : Pile l) (g : Pile r) (eq : labels l = labels r) : l = r := by
  induction l using reverseRecOn generalizing r with
  | nil => simpa [labels] using eq
  | append_singleton l p ih =>
    cases r using reverseRecOn with
    | nil => simp [labels] at eq
    | append_singleton r q =>
      simp only [labels,map_append,map_cons,map_nil] at eq
      have len := congrArg length eq
      simp only [length_append,length_map,length_singleton] at len
      obtain ⟨a,b⟩ := append_inj eq (by simp only [length_map]; omega)
      have e := (cons.inj b).1
      obtain rfl := ih h.left g.left a
      have he := Prod.ext (le_antisymm (h.last_le g e) (g.last_le h e.symm)) e
      rw [he]

theorem Pile.add_label (h : Pile l)
    (b : y = 0 ∨ 0 < (labels l).reverse.count (y-1) + (labels l).reverse.count (y+1)) :
    ∃ p : Site, p.2 = y ∧ Pile (l++[p]) := by
  let B := l.toFinset.filter (fun a => near a.2 y)
  have mem (q : Site) : q ∈ B ↔ q ∈ l ∧ near q.2 y := by simp [B]
  rcases B.eq_empty_or_nonempty with empty|some
  · have none (z : ℤ) (e : near z y) : (labels l).reverse.count z = 0 := by
      apply count_eq_zero_of_not_mem
      intro u
      obtain ⟨a,ha,ha'⟩ := mem_map.mp (mem_reverse.mp u : z ∈ l.map Prod.snd)
      have v := (mem a).mpr ⟨ha,ha' ▸ e⟩
      simp [empty] at v
    have ey : y = 0 := by
      have u := none (y-1) (by unfold near; omega)
      have v := none (y+1) (by unfold near; omega)
      omega
    subst y
    refine ⟨origin,rfl,h.add (by unfold parity origin; decide) (.inl rfl) ?_⟩
    intro q hq g
    have v := (mem q).mpr ⟨hq,g⟩
    simp [empty] at v
  · obtain ⟨a,ua,big⟩ := B.exists_max_image (fun q => q.1+lag q.2 y) some
    obtain ⟨ha,e⟩ := (mem a).mp ua
    let p : Site := (a.1+lag a.2 y,y)
    have s : supports a p := ⟨e,rfl⟩
    refine ⟨p,rfl,h.add (s.parity_of (h.grid a ha))
      (.inr ⟨a,mem_toFinset.mpr ha,s⟩) ?_⟩
    intro q hq g
    have v := big q ((mem q).mpr ⟨hq,g⟩)
    change q.1 < a.1+lag a.2 y
    unfold lag at *
    split_ifs at * <;> omega

theorem Pile.extend (h : Pile l) (b : permit (labels l).reverse y) :
    ∃ p : Site, p.2 = y ∧ Pile (l++[p]) :=
  h.add_label (by unfold permit at b; omega)

theorem pile_exists (h : access [] t) : ∃ l, Pile l ∧ labels l = t := by
  induction t using reverseRecOn with
  | nil => exact ⟨[],⟨Pairwise.nil,by simp,by simp⟩,rfl⟩
  | append_singleton t y ih =>
    obtain ⟨a,b⟩ := (access_snoc t y).mp h
    obtain ⟨l,hl,rfl⟩ := ih a
    obtain ⟨p,rfl,hp⟩ := hl.extend b
    exact ⟨l++[p],hp,by simp [labels]⟩

end DirectedAnimals.Acute
