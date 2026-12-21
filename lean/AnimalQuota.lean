import AnimalRecords

/-! Equivalence of the two-neighbor condition and the parent condition at every quota. -/

namespace DirectedAnimals.Quota

open List Acute
open scoped Classical

def both (d : ℕ) (w : List ℤ) : Prop :=
  ∀ s y t, w = s++y::t → y = 0 ∨ d ≤ s.count (y-1) + s.count (y+1)

variable {d : ℕ} {c y : ℤ} {u v w : List ℤ}

theorem both.left (h : both d (u++v)) : both d u := by
  intro a y b eq
  exact h a y (b++v) (by rw [eq,append_assoc,cons_append])

theorem both.wall (hd : 0 < d) (h : both d w) (f : c ∉ w) (a : y ∈ w) :
    (0 < c → y < c) ∧ (c < 0 → c < y) := by
  induction w using reverseRecOn generalizing y with
  | nil => contradiction
  | append_singleton w z ih =>
    have old : c ∉ w := fun e => f (mem_append_left _ e)
    rcases mem_append.mp a with b|b
    · exact ih h.left old b
    obtain rfl := mem_singleton.mp b
    have ne : c ≠ y := by rintro rfl; simp at f
    rcases h w y [] rfl with e|e
    · omega
    have g : y-1 ∈ w ∨ y+1 ∈ w := by
      rw [← count_pos_iff,← count_pos_iff]
      omega
    rcases g with g|g
    · have j := ih h.left old g
      omega
    · have j := ih h.left old g
      omega

theorem both.ready (hd : 0 < d) (h : both d w) : ready d w := by
  intro c hc s t eq
  obtain ⟨a,b,e,f⟩ := first_split (show c ∈ s++[c] by simp)
  have eh : w = a++c::(b++t) := by
    rw [← cons_append,← append_assoc,← e,append_assoc]
    exact eq
  rw [eh] at h
  have r := (h a c _ rfl).resolve_left hc
  have ha := h.left
  have enough : d ≤ a.count (parRow c) := by
    unfold parRow
    split
    · have z : c+1 ∉ a := fun g => by have := ha.wall hd f g; omega
      rw [count_eq_zero.mpr z] at r
      omega
    · have z : c-1 ∉ a := fun g => by have := ha.wall hd f g; omega
      rw [count_eq_zero.mpr z] at r
      omega
  have cnt := congrArg (count (parRow c)) e
  simp only [count_append,count_cons_of_ne (par_ne c).symm,count_nil] at cnt
  omega

theorem ready.both (h : ready d w) : both d w := by
  intro a c b e
  by_cases hc : c = 0
  · exact .inl hc
  have t := h c hc a b e
  unfold parRow at t
  split at t <;> omega

theorem make_pile (hd : 0 < d) (h : both d w) : ∃ l, Pile l ∧ labels l = w := by
  induction w using reverseRecOn with
  | nil => exact ⟨[],⟨Pairwise.nil,by simp,by simp⟩,rfl⟩
  | append_singleton w y ih =>
    obtain ⟨l,hl,rfl⟩ := ih h.left
    have b := h (labels l) y [] rfl
    obtain ⟨p,rfl,hp⟩ := hl.add_label (y:=y) (by rw [count_reverse,count_reverse]; omega)
    exact ⟨l++[p],hp,by simp [labels]⟩

structure AnimalAt (d : ℕ) (A : Shape) : Prop where
  root : origin ∈ A
  grid : ∀ p ∈ A, parity p
  grow : ∀ p ∈ A, supported A p
  rule : ∀ p ∈ A, p.2 = 0 ∨ d ≤ earlier A p (p.2-1) + earlier A p (p.2+1)

def pop (A : Shape) (y : ℤ) := (A.filter (fun p => p.2 = y)).card

abbrev AtProfile (d : ℕ) (P : Pops) :=
  {A : Shape // AnimalAt d A ∧ ∀ y, pop A y = P y}

variable {l : List Site} {P : Pops}

theorem acute_iff (A : Shape) : AnimalAt 2 A ↔ Animal A := by
  constructor <;> intro h <;> exact ⟨h.root,h.grid,h.grow,h.rule⟩

theorem pop_eq (o : ordered l) (y : ℤ) :
    pop l.toFinset y = (labels l).count y := by
  let g : Site → Bool := fun p => p.2 == y
  have e : l.toFinset.filter (fun p => p.2 = y) = (l.filter g).toFinset := by
    ext p
    simp [g]
  rw [pop,e,toFinset_card_of_nodup (o.nodup.filter g),count_eq_countP,labels,
    countP_map,countP_eq_length_filter]
  rfl

theorem both_iff (o : ordered l) :
    both d (labels l) ↔ ∀ p ∈ l.toFinset, p.2 = 0 ∨
       d ≤ earlier l.toFinset p (p.2-1) + earlier l.toFinset p (p.2+1) := by
  constructor
  · intro h p hp
    obtain ⟨a,b,rfl⟩ := mem_iff_append.mp (mem_toFinset.mp hp)
    rw [earlier_eq o (by unfold near; omega : near (p.2-1) p.2),
        earlier_eq o (by unfold near; omega : near (p.2+1) p.2),
        count_reverse,count_reverse]
    exact h (labels a) p.2 (labels b) (by simp [labels])
  · intro h a y b eq
    obtain ⟨s,v,rfl,rfl,e⟩ := map_eq_append_iff.mp eq
    obtain ⟨p,t,rfl,rfl,_⟩ := map_eq_cons_iff.mp e
    have u := h p (by simp)
    rw [earlier_eq o (by unfold near; omega : near (p.2-1) p.2),
        earlier_eq o (by unfold near; omega : near (p.2+1) p.2),
        count_reverse,count_reverse] at u
    exact u

theorem list_exists (A : AtProfile d P) :
    ∃ l : List Site, l.toFinset = A.val ∧ Pile l ∧ both d (labels l) := by
  have h := A.property.1
  obtain ⟨l,eq,o,_⟩ := order_exists h.grid (supported_init h.grow)
  have a : AnimalAt d l.toFinset := eq.symm ▸ h
  exact ⟨l,eq,⟨o,fun p hp => a.grid p (mem_toFinset.mpr hp),
    fun p hp => a.grow p (mem_toFinset.mpr hp)⟩,(both_iff o).mpr a.rule⟩

theorem from_list (h : Pile l) (b : both d (labels l)) (hp : 0 < P 0)
    (e : ∀ y, (labels l).count y = P y) :
    AnimalAt d l.toFinset ∧ ∀ y, pop l.toFinset y = P y := by
  refine ⟨⟨?_,fun p u => h.grid p (mem_toFinset.mp u),
     fun p u => h.grow p (mem_toFinset.mp u),(both_iff h.order).mp b⟩,
     fun y => (pop_eq h.order y).trans (e y)⟩
  cases l with
  | nil => have := e 0; simp [labels] at this; omega
  | cons a l => rw [← h.init]; simp

end DirectedAnimals.Quota
