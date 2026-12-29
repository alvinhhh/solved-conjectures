import InnerCuts
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.EquivFin

open InnerMatrix

/-!
# A normal form with finite intersections of two-step domains

A test (u,v,t) allows x when the first sandwich v,u is defined
and its value is fixed on both sides by t. A finite list of tests
and a single output sandwich suffice, also for infinite monoids.
-/

namespace DiagramTest

variable {S : Type} [Monoid S]

def fixes (s x : S) : Prop := s*x = x ∧ x*s = x

theorem fixes_one (x : S) : fixes 1 x := ⟨one_mul x, mul_one x⟩

private theorem sandwich (a u x v b : S) :
    a * u * x * (v*b) = a * (u*x*v) * b := by simp only [mul_assoc]


theorem fixes_comp {u v x t : S} (hp : fixes (v*u) x) (ht : fixes t (u*x*v)) :
    fixes (v*t*u) x := InnerCuts.slide v u t x hp ht

def Dom (R : Graph S) (x : S) : Prop := ∃ y, R.rel x y

def cut (D : S → Prop) : Graph S := ⟨fun x y => D x ∧ x = y⟩

structure Guard (S : Type) where
  u : S
  v : S
  t : S

def Guard.holds (c : Guard S) (x : S) : Prop :=
  fixes (c.v*c.u) x ∧ fixes c.t (c.u*x*c.v)

def meets (L : List (Guard S)) (x : S) : Prop := ∀ c ∈ L, c.holds x

theorem meets_cons (c : Guard S) (L : List (Guard S)) (x : S) :
    meets (c::L) x ↔ c.holds x ∧ meets L x := by
  simp [meets]

theorem meets_append (L K : List (Guard S)) (x : S) :
    meets (L ++ K) x ↔ meets L x ∧ meets K x := by
  simp [meets, or_imp, forall_and]

def pull (u v : S) : List (Guard S) → List (Guard S)
  | [] => []
  | c::L => ⟨u,v,c.v*c.u⟩ :: ⟨c.u*u,v*c.v,c.t⟩ :: pull u v L

theorem meets_pull (u v : S) (L : List (Guard S)) (x : S) (hp : fixes (v*u) x) :
    meets (pull u v L) x ↔ meets L (u*x*v) := by
  induction L with
  | nil => simp [pull, meets]
  | cons c L ih =>
    rw [pull,meets_cons,meets_cons,ih,meets_cons]
    change ((fixes (v*u) x ∧ fixes (c.v*c.u) (u*x*v)) ∧
      (fixes (v*c.v*(c.u*u)) x ∧ fixes c.t (c.u*u*x*(v*c.v))) ∧
      meets L (u*x*v)) ↔
      (fixes (c.v*c.u) (u*x*v) ∧ fixes c.t (c.u*(u*x*v)*c.v)) ∧ meets L (u*x*v)
    rw [sandwich,← mul_assoc (v*c.v),mul_assoc v c.v c.u]
    constructor
    · rintro ⟨⟨_,h⟩,⟨_,k⟩,hl⟩
      exact ⟨⟨h,k⟩,hl⟩
    · rintro ⟨⟨h,k⟩,hl⟩
      exact ⟨⟨hp,h⟩,⟨fixes_comp hp h,k⟩,hl⟩

structure Form (S : Type) where
  u : S
  v : S
  guards : List (Guard S)

namespace Form

def accepts (A : Form S) (x : S) : Prop := fixes (A.v*A.u) x ∧ meets A.guards x

def graph (A : Form S) : Graph S := ⟨fun x y => A.accepts x ∧ A.u*x*A.v = y⟩

def next (A B : Form S) : Form S :=
  ⟨B.u*A.u,A.v*B.v,A.guards ++ (⟨A.u,A.v,B.v*B.u⟩ :: pull A.u A.v B.guards)⟩

theorem accepts_next (A B : Form S) (x : S) :
    (A.next B).accepts x ↔ A.accepts x ∧ B.accepts (A.u*x*A.v) := by
  unfold accepts next
  dsimp only
  rw [meets_append, meets_cons]
  change (_ ∧ meets A.guards x ∧
    (fixes (A.v*A.u) x ∧ fixes (B.v*B.u) (A.u*x*A.v)) ∧ _) ↔ _
  constructor
  · rintro ⟨_,ha,⟨hp,ht⟩,hb⟩
    exact ⟨⟨hp,ha⟩,ht,(meets_pull _ _ _ _ hp).mp hb⟩
  · rintro ⟨⟨hp,ha⟩,ht,hb⟩
    refine ⟨?_,ha,⟨hp,ht⟩,(meets_pull _ _ _ _ hp).mpr hb⟩
    rw [← mul_assoc (A.v*B.v),mul_assoc A.v B.v B.u]
    exact fixes_comp hp ht

theorem graph_next (A B : Form S) : (A.next B).graph = A.graph * B.graph := by
  apply Graph.ext
  funext x y
  apply propext
  change ((A.next B).accepts x ∧ B.u*A.u*x*(A.v*B.v) = y) ↔
      ∃ z, (A.accepts x ∧ A.u*x*A.v = z) ∧ B.accepts z ∧ B.u*z*B.v = y
  rw [accepts_next,sandwich]
  constructor
  · rintro ⟨⟨ha,hb⟩,e⟩
    exact ⟨_,⟨ha,rfl⟩,hb,e⟩
  · rintro ⟨_,⟨ha,rfl⟩,hb,e⟩
    exact ⟨⟨ha,hb⟩,e⟩


end Form

theorem guard_cut (c : Guard S) :
    cut c.holds = phi c.v c.u * phi c.t 1 * phi c.u c.v := by
  apply Graph.ext
  funext x z
  apply propext
  change ((fixes (c.v*c.u) x ∧ fixes c.t (c.u*x*c.v)) ∧ x = z) ↔
    ∃ y, (∃ w, (c.v*c.u*x = x ∧ x*(c.v*c.u) = x ∧ c.u*x*c.v = w) ∧
      c.t*1*w = w ∧ w*(c.t*1) = w ∧ 1*w*c.t = y) ∧
        (phi c.u c.v).rel y z
  simp only [mul_one, one_mul]
  constructor
  · rintro ⟨⟨⟨ha,hb⟩,hc,hd⟩,rfl⟩
    have h := InnerCuts.backwards c.v c.u x ⟨ha,hb⟩
    exact ⟨_,⟨_,⟨ha,hb,rfl⟩,hc,hd,hd⟩,h.1.1,h.1.2,h.2⟩
  · rintro ⟨y,⟨_,⟨ha,hb,rfl⟩,hc,hd,he⟩,hz⟩
    rw [hd] at he
    subst y
    exact ⟨⟨⟨ha,hb⟩,hc,hd⟩,(InnerCuts.backwards c.v c.u x ⟨ha,hb⟩).2.symm.trans hz.2.2⟩


theorem of_list (L : List (Guard S)) :
    InnerCuts.Cut S {x | meets L x} := by
  induction L with
  | nil =>
    have he : {x : S | meets [] x} = Set.univ := by
      ext x
      simp [meets]
    rw [he]
    exact .all
  | cons c L ih =>
    have he : {x | meets (c::L) x} = {x | meets L x} ∩ InnerCuts.test c.v c.u c.t := by
      ext x
      exact (meets_cons _ _ _).trans and_comm
    rw [he]
    exact .add _ _ _ ih

theorem to_list (D : Set S) (h : InnerCuts.Cut S D) :
    ∃ L : List (Guard S), ∀ x, x ∈ D ↔ meets L x := by
  induction h with
  | all => exact ⟨[],by simp [meets]⟩
  | add g h t _ ih =>
    obtain ⟨L,hL⟩ := ih
    refine ⟨⟨h,g,t⟩::L,fun x => ?_⟩
    rw [Set.mem_inter_iff,hL x,meets_cons]
    exact and_comm

theorem Form.graph_mem (A : Form S) : A.graph ∈ Inn S := by
  apply (InnerCuts.normal_form _).mpr
  have he : {x | A.accepts x} =
      {x | meets A.guards x} ∩ InnerCuts.test A.v A.u 1 := by
    ext x
    change (fixes (A.v*A.u) x ∧ meets A.guards x) ↔
      meets A.guards x ∧ fixes (A.v*A.u) x ∧ fixes 1 (A.u*x*A.v)
    simp only [fixes_one, and_true]
    exact and_comm
  refine ⟨{x | A.accepts x},A.v,A.u,?_,fun _ h => h.1,rfl⟩
  rw [he]
  exact .add _ _ _ (of_list A.guards)

theorem normal (R : Graph S) : R ∈ Inn S ↔ ∃ A : Form S, R = A.graph := by
  constructor
  · intro hr
    obtain ⟨D,g,h,hd,hp,rfl⟩ := InnerCuts.form_of_mem hr
    obtain ⟨L,hL⟩ := to_list D hd
    refine ⟨⟨h,g,L⟩,?_⟩
    apply Graph.ext
    funext x y
    apply propext
    exact and_congr ⟨fun hx => ⟨hp x hx,(hL x).mp hx⟩,fun t => (hL x).mpr t.2⟩ Iff.rfl
  · rintro ⟨A,rfl⟩
    exact A.graph_mem

def separates (D : S → Prop) (x : S) : Prop :=
  ∃ c : Guard S, (∀ y, D y → c.holds y) ∧ ¬ c.holds x

def fits (R : Graph S) : Prop :=
  (∃ u v, ∀ x y, R.rel x y → fixes (v*u) x ∧ u*x*v = y) ∧
    ∀ x, ¬ Dom R x → separates (Dom R) x

theorem fits_of_mem {R : Graph S} (hr : R ∈ Inn S) : fits R := by
  obtain ⟨A,rfl⟩ := (normal R).mp hr
  refine ⟨⟨A.u,A.v,fun _ _ h => ⟨h.1.1,h.2⟩⟩,?_⟩
  intro x hn
  have hno : ¬ A.accepts x := fun hp => hn ⟨_,hp,rfl⟩
  by_cases hp : fixes (A.v*A.u) x
  · have hf : ¬ meets A.guards x := fun h => hno ⟨hp,h⟩
    unfold meets at hf
    obtain ⟨c,hh⟩ := not_forall.mp hf
    obtain ⟨hc,he⟩ := not_imp.mp hh
    refine ⟨c,?_,he⟩
    rintro y ⟨z,hy,_⟩
    exact hy.2 c hc
  · refine ⟨⟨A.u,A.v,1⟩,?_,fun h => hp h.1⟩
    rintro y ⟨z,hy,_⟩
    exact ⟨hy.1, fixes_one _⟩

theorem pack [Finite S] {R : Graph S} (h : fits R) :
    ∃ A : Form S, R = A.graph ∧ A.guards.length = Nat.card {x // ¬ Dom R x} := by
  classical
  obtain ⟨⟨u,v,hp⟩,hs⟩ := h
  let := Fintype.ofFinite {x // ¬ Dom R x}
  let g : {x // ¬ Dom R x} → Guard S := fun x => (hs x.val x.property).choose
  let L := Finset.univ.toList.map g
  have he (x : S) : Dom R x ↔ meets L x := by
    constructor
    · intro hx c hc
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hc
      exact (hs w.val w.property).choose_spec.1 x hx
    · intro hx
      by_contra hn
      let w : {x // ¬ Dom R x} := ⟨x,hn⟩
      have hw : g w ∈ L := List.mem_map.mpr ⟨w,by simp,rfl⟩
      exact (hs x hn).choose_spec.2 (hx _ hw)
  refine ⟨⟨u,v,L⟩,?_,?_⟩
  · apply Graph.ext
    funext x y
    apply propext
    constructor
    · intro hxy
      exact ⟨⟨(hp x y hxy).1,(he x).mp ⟨_,hxy⟩⟩,(hp x y hxy).2⟩
    · rintro ⟨⟨_,hl⟩,hy⟩
      obtain ⟨z,hz⟩ := (he x).mpr hl
      change u*x*v = y at hy
      rw [← hy,(hp x z hz).2]
      exact hz
  · change L.length = _
    simp [L,Nat.card_eq_fintype_card]

theorem first_order [Finite S] (R : Graph S) : R ∈ Inn S ↔ fits R := by
  refine ⟨fits_of_mem,fun h => ?_⟩
  obtain ⟨A,rfl,_⟩ := pack h
  exact A.graph_mem

end DiagramTest
