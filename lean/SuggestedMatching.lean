import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Image
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-! Alternating walks for maximum 3-matchings of a labeled type graph. -/
namespace SuggestedMatching
open Finset

/-- A type is a label below m. Different labels may have the same two endpoints. -/
structure Graph where
  n : ℕ
  m : ℕ
  ends : ℕ → Finset (Fin n)

abbrev Labels := Finset ℕ
abbrev Vertex (G : Graph) := Fin G.n
variable {G : Graph} {H J : Labels} {a x y z : Vertex G} {e f : ℕ}

def Edge (G : Graph) (e : ℕ) (x y : Vertex G) : Prop :=
  e < G.m ∧ x ≠ y ∧ G.ends e = {x,y}

def degree (G : Graph) (H : Labels) (v : Vertex G) : ℕ :=
  (H.filter (fun i => v ∈ G.ends i)).card

def fits (G : Graph) (H : Labels) : Prop :=
  H ⊆ range G.m ∧ ∀ v, degree G H v ≤ 3

def cost (G : Graph) (H : Labels) : ℕ :=
  ∑ v, degree G H v ^ 2

structure Best (G : Graph) (H : Labels) : Prop where
  valid : fits G H
  largest : ∀ J, fits G J → J.card ≤ H.card
  balance : ∀ J, fits G J → J.card = H.card → cost G H ≤ cost G J

theorem exists_best (G : Graph) : ∃ H, Best G H := by
  classical
  let S := (range G.m).powerset.filter (fits G)
  have hmem (J : Labels) : J ∈ S ↔ fits G J := by
    change J ∈ filter _ _ ↔ _
    rw [mem_filter,mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.1,h⟩⟩
  have h0 : (∅ : Labels) ∈ S := (hmem _).mpr (by simp [fits,degree])
  obtain ⟨K,hK,hmax⟩ := exists_max_image S card ⟨_,h0⟩
  let T := S.filter (fun J => J.card = K.card)
  have hKT : K ∈ T := mem_filter.mpr ⟨hK,rfl⟩
  obtain ⟨H,hH,hmin⟩ := exists_min_image T (cost G) ⟨K,hKT⟩
  obtain ⟨hs,he⟩ := mem_filter.mp hH
  refine ⟨H,(hmem _).mp hs,?_,?_⟩
  · intro J hj
    rw [he]
    exact hmax J ((hmem J).mpr hj)
  · intro J hj hc
    exact hmin J (mem_filter.mpr ⟨(hmem _).mpr hj,hc.trans he⟩)

private def unitAt {α : Type} [DecidableEq α] (v w : α) : ℕ := if v = w then 1 else 0

private theorem insert_degree (he : Edge G e x y) (hj : e ∉ J) (v : Vertex G) :
    degree G (insert e J) v = degree G J v + unitAt v x + unitAt v y := by
  unfold degree
  rw [filter_insert,he.2.2]
  have hf : e ∉ filter (fun i => v ∈ G.ends i) J := by
    intro h
    exact hj (mem_filter.mp h).1
  by_cases h : v = x
  · subst v
    simp [unitAt, he.2.1, card_insert_of_notMem hf]
  · by_cases hy : v = y
    · subst v
      simp [unitAt,h,card_insert_of_notMem hf]
    · simp [unitAt,h,hy]

theorem Best.saturated (h : Best G H) (hx : degree G H x < 3)
    (he : Edge G e x y) (hm : e ∉ H) : degree G H y = 3 := by
  have hu := h.valid.2 y
  by_contra hne
  have ht : fits G (insert e H) := by
    refine ⟨insert_subset (mem_range.mpr he.1) h.valid.1,?_⟩
    intro v
    rw [insert_degree he hm]
    by_cases h1 : v = x
    · subst v
      simp [unitAt,he.2.1]
      omega
    · by_cases h2 : v = y
      · subst v
        simp [unitAt,h1]
        omega
      · simpa [unitAt,h1,h2] using h.valid.2 v
  have hn := h.largest _ ht
  rw [card_insert_of_notMem hm] at hn
  omega

/-- All degree changes cancel except for a gain at the start and a loss at the end. -/
private structure Shift (G : Graph) (H J : Labels) (a z : Vertex G) : Prop where
  included : J ⊆ range G.m
  size : J.card = H.card
  degree_eq : ∀ v, degree G J v + unitAt v z = degree G H v + unitAt v a

private theorem no_drop (h : Best G H) (ha : degree G H a ≤ 1) (t : Shift G H J a z) :
    degree G H z < 3 := by
  by_contra hn
  have hz : degree G H z = 3 := by have := h.valid.2 z; omega
  have haz : a ≠ z := by rintro rfl; omega
  have hj : fits G J := by
    refine ⟨t.included,?_⟩
    intro v
    have q := t.degree_eq v
    have hb := h.valid.2 v
    by_cases e : v = a
    · subst v
      simp [unitAt,haz] at q
      omega
    · simp only [unitAt,ite_eq_right e] at q
      omega
  have hc := h.balance J hj t.size
  have htotal : cost G J + 5 ≤ cost G H + 3 := by
    have hp (v : Vertex G) : degree G J v ^ 2 + (if v = z then 5 else 0) ≤
        degree G H v ^ 2 + (if v = a then 3 else 0) := by
      have q := t.degree_eq v
      by_cases e : v = z
      · subst v
        simp [unitAt,haz.symm,hz] at q
        have ht : degree G J z = 2 := by omega
        simp [ht,hz,haz.symm]
      · by_cases ea : v = a
        · subst v
          simp [unitAt,haz] at q
          rcases (show degree G H a = 0 ∨ degree G H a = 1 by omega) with h0 | h1
          · simp [q,h0,haz]
          · simp [q,h1,haz]
        · simp [unitAt,e,ea] at q
          simp [q,e,ea]
    have total := sum_le_sum (s := univ) fun v _ => hp v
    have singleton (i : Vertex G) (b : ℕ) :
        (∑ v : Vertex G, if v = i then b else 0) = b := by
      rw [sum_eq_single i]
      · simp
      · intro j _ hn
        simp [hn]
      · simp
    simpa only [sum_add_distrib,singleton,cost] using total
  omega

private theorem exchange (t : Shift G H J a x)
    (he : Edge G e x y) (hf : Edge G f y z) (he' : e ∉ J) (hf' : f ∈ J) :
    Shift G H ((insert e J).erase f) a z := by
  have hm : f ∈ insert e J := mem_insert_of_mem hf'
  refine ⟨(erase_subset _ _).trans (insert_subset (mem_range.mpr he.1) t.included),?_,?_⟩
  · rw [card_erase_of_mem hm,card_insert_of_notMem he',t.size]
    omega
  intro v
  have step := insert_degree hf (notMem_erase f (insert e J)) v
  rw [insert_erase hm,insert_degree he he'] at step
  have prev := t.degree_eq v
  omega

/-- Even positions of walks starting at a low-degree vertex. A step follows
an extra type and then a suggested type. Repetition is allowed. -/
inductive Walk (G : Graph) (H : Labels) : ℕ → Vertex G → Prop where
  | start {a : Vertex G} : degree G H a ≤ 1 → Walk G H 0 a
  | step {i : ℕ} {x y z : Vertex G} {e f : ℕ} : Walk G H i x →
      Edge G e x y → e ∉ H → Edge G f y z → f ∈ H → Walk G H (i+1) z

private def Earliest (G : Graph) (H : Labels) (n : ℕ) (z : Vertex G) : Prop :=
  ∀ j < n, ¬Walk G H j z

/-- Added edges touch earlier even positions. Removed edges can also touch
the current position. Saturated vertices cannot witness either condition. -/
private structure Trace (G : Graph) (H J : Labels) (n : ℕ) (a x : Vertex G)
    : Prop extends Shift G H J a x where
  low : degree G H a ≤ 1
  added : ∀ e ∈ J, e ∉ H → ∃ v ∈ G.ends e, degree G H v < 3 ∧ ∃ i < n, Walk G H i v
  removed : ∀ f ∈ H, f ∉ J → ∃ v ∈ G.ends f, degree G H v < 3 ∧ ∃ i ≤ n, Walk G H i v

private theorem short_walk (h : Best G H) {n : ℕ} (p : Walk G H n x)
    (first : Earliest G H n x) : degree G H x < 3 ∧ ∃ a J, Trace G H J n a x := by
  induction p with
  | @start a ha =>
    refine ⟨by omega,a,H,⟨h.valid.1,rfl,fun _ => rfl⟩,ha,?_,?_⟩
    · exact fun _ hm hn => (hn hm).elim
    · exact fun _ hm hn => (hn hm).elim
  | @step i x y z e f p he he0 hf hf0 ih =>
    have prev : Earliest G H i x := by
      intro j hj pj
      exact first (j+1) (by omega) (.step pj he he0 hf hf0)
    obtain ⟨hx,a,J,t⟩ := ih prev
    have hy := h.saturated hx he he0
    have fresh : e ∉ J := by
      intro hm
      obtain ⟨v,hv,hu,j,hj,pj⟩ := t.added _ hm he0
      rw [he.2.2] at hv
      rcases mem_insert.mp hv with rfl | h1
      · exact prev j hj pj
      · obtain rfl := mem_singleton.mp h1
        omega
    have kept : f ∈ J := by
      by_contra h0
      obtain ⟨v,hv,hu,j,hj,pj⟩ := t.removed _ hf0 h0
      rw [hf.2.2] at hv
      rcases mem_insert.mp hv with rfl | h1
      · omega
      · obtain rfl := mem_singleton.mp h1
        exact first j (by omega) pj
    have t' := exchange t.toShift he hf fresh kept
    have hz := no_drop h t.low t'
    refine ⟨hz,a,_,t',t.low,?_,?_⟩
    · intro g hg hg0
      rcases mem_insert.mp (mem_of_mem_erase hg) with rfl | old
      · exact ⟨x,by simp [he.2.2],hx,i,by omega,p⟩
      · obtain ⟨v,hv,hu,j,hj,pj⟩ := t.added _ old hg0
        exact ⟨v,hv,hu,j,by omega,pj⟩
    · intro g hg hg0
      by_cases eq : g = f
      · subst g
        exact ⟨z,by simp [hf.2.2],hz,i+1,le_rfl,.step p he he0 hf hf0⟩
      · have old : g ∉ J := fun hm => hg0 (mem_erase.mpr ⟨eq,mem_insert_of_mem hm⟩)
        obtain ⟨v,hv,hu,j,hj,pj⟩ := t.removed _ hg old
        exact ⟨v,hv,hu,j,by omega,pj⟩

def Inner (G : Graph) (H : Labels) (x : Vertex G) : Prop := ∃ n, Walk G H n x

def Outer (G : Graph) (H : Labels) (y : Vertex G) : Prop :=
  ∃ x e, Inner G H x ∧ Edge G e x y ∧ e ∉ H

theorem Best.inner_degree (h : Best G H) (hx : Inner G H x) : degree G H x < 3 := by
  classical
  unfold Inner at hx
  have p := Nat.find_spec hx
  exact (short_walk h p (fun j hj => Nat.find_min hx hj)).1

theorem Best.outer_degree (h : Best G H) (hy : Outer G H y) : degree G H y = 3 := by
  obtain ⟨x,e,hx,he,he0⟩ := hy
  exact h.saturated (h.inner_degree hx) he he0

theorem outer_step (hy : Outer G H y) (hf : Edge G f y z) (hf0 : f ∈ H) :
    Inner G H z := by
  obtain ⟨x,e,⟨n,p⟩,he,he0⟩ := hy
  exact ⟨n+1,.step p he he0 hf hf0⟩

theorem inner_second (hx : Inner G H x) (hd : degree G H x = 2) :
    ∃ y f, Outer G H y ∧ Edge G f y x ∧ f ∈ H := by
  obtain ⟨n,p⟩ := hx
  cases p with
  | start h => omega
  | @step i u y x e f p he he0 hf hf0 =>
    exact ⟨y,f,⟨u,e,⟨i,p⟩,he,he0⟩,hf,hf0⟩

end SuggestedMatching

/-! Disjoint certificates of greedy acceptance, for individual draw histories. -/
namespace SuggestedMatching
open Finset

/-- Edge conflict includes equality for any actual label. -/
def Meet (G : Graph) (e f : ℕ) : Prop :=
  ∃ v, v ∈ G.ends e ∧ v ∈ G.ends f

variable {G : Graph} {H A : Labels} {e f d : ℕ}
variable {clock : ℕ → ℕ} {m : ℕ}

/-- The clock of a label is its first occurrence, or a value beyond m if it
never occurs. These two properties suffice and follow from greedy acceptance. -/
structure Greedy (G : Graph) (H A : Labels) (clock : ℕ → ℕ) (m : ℕ) : Prop where
  disjoint : ∀ {e f}, e ∈ A → f ∈ A → e ≠ f → ¬ Meet G e f
  blocked : ∀ {e}, e ∈ H → clock e ≤ m → e ∉ A →
    ∃ f ∈ H, f ∈ A ∧ Meet G e f ∧ clock f < clock e

structure First (G : Graph) (H : Labels) (clock : ℕ → ℕ) (m e : ℕ) : Prop where
  chosen : e ∈ H
  time : clock e ≤ m
  ahead : ∀ f ∈ H, f ≠ e → Meet G e f → clock e < clock f

structure Bonus (G : Graph) (H : Labels) (clock : ℕ → ℕ) (m e f d : ℕ) : Prop where
  chosen : e ∈ H
  link : f ∈ H
  shape : ∃ x y, Edge G f x y ∧ x ∈ G.ends e ∧ y ∈ G.ends d
  apart : ¬Meet G e d
  first : First G H clock m d
  early : clock d < clock f
  middle : clock f < clock e
  time : clock e ≤ m
  late : ∀ j ∈ H, j ≠ e → j ≠ f → Meet G e j → clock e < clock j

theorem First.taken (h : First G H clock m e) (g : Greedy G H A clock m) : e ∈ A := by
  by_contra he
  obtain ⟨f,hf,_,hc,lt⟩ := g.blocked h.chosen h.time he
  exact lt.asymm (h.ahead _ hf (by intro eq; subst f; omega) hc)

private theorem Bonus.left (h : Bonus G H clock m e f d) : Meet G e f := by
  obtain ⟨x,y,he,hx,_⟩ := h.shape
  exact ⟨x,hx,by simp [he.2.2]⟩

private theorem Bonus.right (h : Bonus G H clock m e f d) : Meet G f d := by
  obtain ⟨x,y,he,_,hy⟩ := h.shape
  exact ⟨y,by simp [he.2.2],hy⟩

theorem Bonus.taken (h : Bonus G H clock m e f d) (g : Greedy G H A clock m) : e ∈ A := by
  have hd := h.first.taken g
  have block : f ∉ A := by
    intro hf
    have lt := h.early
    exact g.disjoint hf hd (by intro eq; subst f; omega) h.right
  by_contra he
  obtain ⟨j,hj,hit,hc,lt⟩ := g.blocked h.chosen h.time he
  have ne : j ≠ f := fun eq => block (eq ▸ hit)
  exact lt.asymm (h.late _ hj (by intro eq; subst j; omega) ne hc)

theorem First.excludes (h : First G H clock m e) (b : Bonus G H clock m e f d) : False := by
  have lt := b.middle
  exact lt.asymm (h.ahead _ b.link (by intro eq; subst f; omega) b.left)

theorem Bonus.unique {f' d' : ℕ} (h : Bonus G H clock m e f d)
    (h' : Bonus G H clock m e f' d') : f = f' ∧ d = d' := by
  have eq : f' = f := by
    by_contra ne
    have lt := h'.middle
    exact lt.asymm (h.late _ h'.link (by intro eq; subst f'; omega) ne h'.left)
  subst f'
  refine ⟨rfl,?_⟩
  obtain ⟨x,y,he,hx,hy⟩ := h.shape
  obtain ⟨w,hw,hw'⟩ := h'.right
  rw [he.2.2] at hw
  have wy : w = y := by
    rcases mem_insert.mp hw with hw | hw
    · exact (h'.apart ⟨x,hx,hw ▸ hw'⟩).elim
    · exact mem_singleton.mp hw
  subst w
  by_contra bad
  exact (h.first.ahead _ h'.first.chosen (Ne.symm bad) ⟨y,hy,hw'⟩).asymm
    (h'.first.ahead _ h.first.chosen bad ⟨y,hw',hy⟩)

abbrev Credit := ℕ × Option (ℕ × ℕ)

def ValidCredit (G : Graph) (H : Labels) (clock : ℕ → ℕ) (m : ℕ) (c : Credit) : Prop :=
  match c.2 with
  | none => First G H clock m c.1
  | some (f,d) => Bonus G H clock m c.1 f d

/-- For any realization, each unit of credit gives a different accepted label. -/
theorem credits_le (g : Greedy G H A clock m) (C : Finset Credit)
    (h : ∀ c ∈ C, ValidCredit G H clock m c) : C.card ≤ A.card := by
  have sub : C.image Prod.fst ⊆ A := by
    intro x hx
    obtain ⟨⟨e,u⟩,he,rfl⟩ := mem_image.mp hx
    cases u with
    | none => exact First.taken (h _ he) g
    | some p =>
      obtain ⟨f,d⟩ := p
      exact Bonus.taken (h _ he) g
  have inj : Set.InjOn (@Prod.fst ℕ (Option (ℕ × ℕ))) ↑C := by
    rintro ⟨e,u⟩ he ⟨j,v⟩ hj eq
    change e = j at eq
    subst j
    have h1 := h _ he
    have h2 := h _ hj
    rcases u with _ | ⟨f,d⟩ <;> rcases v with _ | ⟨f',d'⟩ <;>
      simp only [ValidCredit] at h1 h2
    · rfl
    · exact (h1.excludes h2).elim
    · exact (h2.excludes h1).elim
    · obtain ⟨rfl,rfl⟩ := h1.unique h2
      rfl
  rw [← card_image_of_injOn inj]
  exact card_le_card sub

end SuggestedMatching

/-! Realized histories and the final two expectation comparisons. -/
namespace SuggestedMatching
open Finset

/-- The head of the list is the last draw. Previously drawn labels keep
their first arrival time. Absent labels get the next unused time. -/
def arrival : List ℕ → ℕ → ℕ
  | [], _ => 1
  | i :: L, e => if e ∈ L then arrival L e else if e = i then L.length+1 else L.length+2

theorem arrival_iff (L : List ℕ) (e : ℕ) : arrival L e ≤ L.length ↔ e ∈ L := by
  induction L with
  | nil => simp [arrival]
  | cons i L ih =>
    rw [arrival,List.length_cons,List.mem_cons]
    by_cases h : e ∈ L
    · exact ⟨fun _ => Or.inr h,fun _ => by rw [ite_eq_left h]; exact (ih.mpr h).trans (by omega)⟩
    · rw [ite_eq_right h]
      by_cases hi : e = i
      · subst i
        simp
      · simp [h,hi]

def Free (G : Graph) (A : Labels) (e : ℕ) : Prop := ∀ f ∈ A, ¬ Meet G e f

noncomputable def play (G : Graph) (H : Labels) : List ℕ → Labels
  | [] => ∅
  | e :: L => by
    classical
    let A := play G H L
    exact if e ∈ H ∧ Free G A e then insert e A else A

variable {G : Graph} {H A : Labels} {e f : ℕ}

theorem play_mono (L : List ℕ) : play G H L ⊆ play G H (e :: L) := by
  rw [play]
  split
  · exact subset_insert _ _
  · exact Subset.rfl

theorem play_member (L : List ℕ) (h : f ∈ play G H L) : f ∈ H ∧ f ∈ L := by
  induction L with
  | nil => simp [play] at h
  | cons e L ih =>
    rw [play] at h
    have old (p : f ∈ play G H L) : f ∈ H ∧ f ∈ e :: L :=
      ⟨(ih p).1,List.mem_cons_of_mem _ (ih p).2⟩
    split at h
    next hc =>
      rcases mem_insert.mp h with rfl | h0
      · exact ⟨hc.1,List.mem_cons_self⟩
      · exact old h0
    next => exact old h

theorem play_greedy (G : Graph) (H : Labels) (L : List ℕ) :
    Greedy G H (play G H L) (arrival L) L.length := by
  classical
  induction L with
  | nil => constructor <;> simp [play,arrival]
  | cons e L ih =>
    constructor
    · intro x y hx hy hne
      rw [play] at hx hy
      split at hx
      next h =>
        rw [ite_eq_left h] at hy
        rcases mem_insert.mp hx with rfl | h1 <;> rcases mem_insert.mp hy with rfl | h2
        · exact (hne rfl).elim
        · exact h.2 _ h2
        · rintro ⟨v,hv,hw⟩
          exact h.2 _ h1 ⟨v,hw,hv⟩
        · exact ih.disjoint h1 h2 hne
      next h =>
        rw [ite_eq_right h] at hy
        exact ih.disjoint hx hy hne
    · intro j hj ht miss
      by_cases old : j ∈ L
      · obtain ⟨f,hf,hit,hme,hlt⟩ :=
          ih.blocked hj ((arrival_iff _ _).mpr old) (fun he => miss (play_mono L he))
        have prev := (play_member L hit).2
        exact ⟨f,hf,play_mono L hit,hme,by simpa [arrival,prev,old] using hlt⟩
      · have eq := (List.mem_cons.mp ((arrival_iff _ _).mp ht)).resolve_right old
        subst j
        have no : ¬ Free G (play G H L) e := by
          intro hfree
          apply miss
          rw [play]
          rw [ite_eq_left (show e ∈ H ∧ Free G (play G H L) e from ⟨hj,hfree⟩)]
          exact mem_insert_self _ _
        obtain ⟨f,hit,hme⟩ : ∃ f ∈ play G H L, Meet G e f := by
          by_contra! hnone
          exact no hnone
        obtain ⟨hf,prev⟩ := play_member L hit
        have le := (arrival_iff L f).mpr prev
        exact ⟨f,hf,play_mono L hit,hme,by simp [arrival,old,prev]; omega⟩

theorem history_bound (G : Graph) (H : Labels) (L : List ℕ) (C : Finset Credit)
    (h : ∀ c ∈ C, ValidCredit G H (arrival L) L.length c) :
    C.card ≤ (play G H L).card := credits_le (play_greedy G H L) C h

/-- The charging inequalities for three suggestions per vertex suffice on
every horizon, with no restriction on the number of exceptional triangles. -/
theorem three_bound {base opt alg b c t : ℝ} (hc : 0 ≤ c)
    (off : 2 * opt ≤ base - max 0 (t - b))
    (on : 318 / 1000 * base + 379 / 100000 * (b+c-t) ≤ alg) :
    159 / 250 * opt ≤ alg := by
  have h0 := le_max_left (0 : ℝ) (t - b)
  have h1 := le_max_right (0 : ℝ) (t - b)
  linarith only [off,on,hc,h0,h1]

/-- Interpolation of two deficiency estimates and compensation for the
components on two and four vertices. -/
theorem two_bound {n d opt alg a p₂ p₄ q₁ q₂ s β g δ : ℝ}
    (hd : d = n - 2 * opt) (lo : a ≤ d) (hi : a + 2*q₁*p₂ + q₂*p₄ - s ≤ d)
    (hg : 0 ≤ g) (hb : 0 ≤ β) (hl : β ≤ 1)
    (short₂ : δ*p₂ ≤ 2*β*g*q₁*p₂) (short₄ : δ*p₄ ≤ β*g*q₂*p₄)
    (on : g*(n-a) - δ*(p₂+p₄) + β*g*s ≤ alg) :
    2*g*opt ≤ alg := by
  have blend : a + β*(2*q₁*p₂ + q₂*p₄ - s) ≤ d := by
    linarith only [mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_left hi hb]
  rw [hd] at blend
  linarith only [mul_le_mul_of_nonneg_left blend hg,short₂,short₄,on]

end SuggestedMatching

/-! The unique maximum 2-matching on a chain of blocks of triangles. -/
namespace SuggestedMatching.Force
open Finset

abbrev Triangle (k : ℕ) := Fin k × Fin k
abbrev Site (k : ℕ) := Triangle k × Fin 3
abbrev Neighborhoods (k : ℕ) := Site k → Finset (Site k)

variable {k : ℕ} {u v w : Site k} {N : Neighborhoods k}

def inside (v : Site k) : Finset (Site k) :=
  if v.2 = 0 then {(v.1,1), (v.1,2)}
  else if v.2 = 1 then {(v.1,0), (v.1,2)}
  else {(v.1,0), (v.1,1)}

/-- The distinguished port zero of a triangle in one block may connect to
either nondistinguished port of any triangle in the following block. -/
def forward (v w : Site k) : Prop :=
  v.2 = 0 ∧ w.2 ≠ 0 ∧ v.1.1.val + 1 = w.1.1.val

structure Legal (N : Neighborhoods k) : Prop where
  symmetric : ∀ {v w}, w ∈ N v → v ∈ N w
  capacity : ∀ v, (N v).card ≤ 2
  types : ∀ {v w}, w ∈ N v → w ∈ inside v ∨ forward v w ∨ forward w v

/-- Twice the cardinality of the chosen edge set. -/
def incidences (N : Neighborhoods k) : ℕ := ∑ v, (N v).card

def Optimal (N : Neighborhoods k) : Prop :=
  Legal N ∧ ∀ M : Neighborhoods k, Legal M → incidences M ≤ incidences N

theorem mem_inside : w ∈ inside v ↔ w.1 = v.1 ∧ w.2 ≠ v.2 := by
  obtain ⟨i,a⟩ := v
  obtain ⟨j,b⟩ := w
  fin_cases a <;> fin_cases b <;> simp [inside]

theorem card_inside (v : Site k) : (inside v).card = 2 := by
  obtain ⟨i,a⟩ := v
  fin_cases a <;> simp [inside]

theorem inside_optimal (k : ℕ) : Optimal (inside (k := k)) := by
  constructor
  · refine ⟨?_, fun v => (card_inside v).le, fun h => Or.inl h⟩
    intro v w h
    obtain ⟨h1,h2⟩ := mem_inside.mp h
    exact mem_inside.mpr ⟨h1.symm,Ne.symm h2⟩
  · intro M hM
    exact sum_le_sum fun v _ => (hM.capacity v).trans (card_inside v).ge

theorem Optimal.saturated (h : Optimal N) (v : Site k) : (N v).card = 2 := by
  have upper := h.1.capacity v
  by_contra ne
  have lt : incidences N < incidences (inside (k := k)) := by
    apply sum_lt_sum
    · intro w _
      exact (h.1.capacity w).trans (card_inside w).ge
    · exact ⟨v,mem_univ _,by rw [card_inside]; omega⟩
  exact lt.not_ge (h.2 _ (inside_optimal k).1)

private theorem nondistinguished (h : Optimal N) (hv : v.2 ≠ 0)
    (prev : ∀ w : Site k, w.1.1.val < v.1.1.val → N w = inside w) :
    N v = inside v := by
  apply eq_of_subset_of_card_le _ (by rw [h.saturated,card_inside])
  intro w hw
  rcases h.1.types hw with hi | hf | hf
  · exact hi
  · exact (hv hf.1).elim
  · have q := h.1.symmetric hw
    have j := hf.2.2
    rw [prev w (by omega)] at q
    have key := (mem_inside.mp q).1
    rw [key] at j
    omega

/-- Every maximum 2-matching is precisely the union of the original triangles,
even if the online rule can choose among maximizers at random. -/
theorem Optimal.unique (h : Optimal N) : N = inside := by
  funext v
  suffices step : ∀ i : ℕ, ∀ u : Site k, u.1.1.val < i → N u = inside u from
    step k v v.1.1.isLt
  intro i
  induction i with
  | zero => intro u hu; omega
  | succ i ih =>
    intro u hu
    have prev (w : Site k) (hw : w.1.1.val < u.1.1.val) : N w = inside w :=
      ih w (by omega)
    by_cases ha : u.2 = 0
    · symm
      apply eq_of_subset_of_card_le _ (by rw [card_inside,h.saturated])
      intro w hw
      obtain ⟨ht,hp⟩ := mem_inside.mp hw
      have he : N w = inside w := nondistinguished h (ha ▸ hp) (by
        intro x hx
        rw [ht] at hx
        exact prev x hx)
      apply h.1.symmetric
      rw [he]
      exact (inside_optimal k).1.symmetric hw
    · exact nondistinguished h ha prev

/-- Number of different triangles in which at least one internal label arrived. -/
def seen (L : Finset (Site k × Site k)) : Finset (Triangle k) :=
  (L.filter fun e => e.2 ∈ inside e.1).image fun e => e.1.1

/-- Distinct accepted types cannot share an endpoint in either orientation. -/
def IsMatching (M : Finset (Site k × Site k)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
    e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

theorem accepted_le_seen (h : Optimal N) {L M : Finset (Site k × Site k)}
    (arrived : M ⊆ L) (allowed : ∀ e ∈ M, e.2 ∈ N e.1)
    (ok : IsMatching M) : M.card ≤ (seen L).card := by
  rw [h.unique] at allowed
  have sub : M.image (fun e => e.1.1) ⊆ seen L := by
    apply image_mono
    exact fun e he => mem_filter.mpr ⟨arrived he,allowed e he⟩
  have inj : Set.InjOn (fun e : Site k × Site k => e.1.1) ↑M := by
    intro e he f hf eq
    by_contra hne
    obtain ⟨h1,h2,h3,h4⟩ := ok e he f hf hne
    obtain ⟨e1,e2⟩ := mem_inside.mp (allowed e he)
    obtain ⟨f1,f2⟩ := mem_inside.mp (allowed f hf)
    change e.1.1 = f.1.1 at eq
    have ne1 : e.1.2 ≠ f.1.2 := fun hh => h1 (Prod.ext eq hh)
    have ne2 : e.1.2 ≠ f.2.2 := fun hh => h2 (Prod.ext (eq.trans f1.symm) hh)
    have ne3 : e.2.2 ≠ f.1.2 := fun hh => h3 (Prod.ext (e1.trans eq) hh)
    have ne4 : e.2.2 ≠ f.2.2 := fun hh => h4 (Prod.ext ((e1.trans eq).trans f1.symm) hh)
    omega
  rw [← card_image_of_injOn inj]
  exact card_le_card sub

end SuggestedMatching.Force
