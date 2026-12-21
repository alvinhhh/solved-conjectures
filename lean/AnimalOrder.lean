import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import AnimalWalk

/-! A canonical linear order for a set of triangular lattice sites.
The labels specify consecutive crossings away from zero in a bridge. -/

namespace DirectedAnimals.Acute

open List
open scoped Classical

abbrev Site := ℕ × ℤ
abbrev Shape := Finset Site

def near (y z : ℤ) : Prop := y-1 ≤ z ∧ z ≤ y+1
def parity (p : Site) : Prop := ((p.1 : ℤ)-p.2) % 2 = 0
def conflict (p q : Site) : Prop := near p.2 q.2 → p.1 < q.1
def ordered (l : List Site) := l.Pairwise conflict
def labels (l : List Site) := l.map Prod.snd

def dst (z : ℤ) := if 0 ≤ z then z+1 else z
def src (z : ℤ) := if 0 ≤ z then z else z+1
def can (x z : ℤ) : Prop := min 0 x - 1 ≤ z ∧ z ≤ max 0 x

def chain (x : ℤ) : List ℤ → Prop
  | [] => True
  | z :: w => can x z ∧ chain (dst z) w

def first (A : Shape) (p : Site) : Prop :=
  p ∈ A ∧ ∀ q ∈ A, q ≠ p → conflict p q

def fits (A : Shape) (x : ℤ) : Prop := ∀ p, first A p → can x p.2

variable {A : Shape} {l t : List Site} {x y z : ℤ} {p q : Site}

theorem ordered.nodup (h : ordered l) : l.Nodup := by
  apply nodup_iff_pairwise_ne.mpr
  apply Pairwise.imp _ h
  intro a b f e
  subst b
  exact (Nat.lt_irrefl _ (f (by unfold near; omega)))

theorem ordered.head (h : ordered (p::l)) : first (p::l).toFinset p := by
  refine ⟨by simp,?_⟩
  intro q hq e
  have u : q ∈ p :: l := mem_toFinset.mp hq
  exact (pairwise_cons.mp h).1 q ((mem_cons.mp u).resolve_left e)

theorem near.symm (h : near y z) : near z y := by unfold near at *; omega

theorem first.exists (ha : ∀ a ∈ A, parity a) (ne : A.Nonempty) :
    ∃ p, first A p := by
  obtain ⟨a,ua,lower⟩ := A.exists_min_image Prod.fst ne
  refine ⟨a,ua,?_⟩
  intro b ub e hab
  have h := lower b ub
  have u := ha a ua
  have v := ha b ub
  unfold parity at u v
  unfold near at hab
  by_contra h'
  exact e (Prod.ext (by omega) (by omega))

/-- Old minimal sites stay within reach if we choose a maximal positive
row, or a minimal row in the absence of positive rows. -/
theorem old_choices (h : fits A x) (ne : ∃ p, first A p) :
    ∃ p, first A p ∧ ∀ q, first A q → can (dst p.2) q.2 := by
  let B := A.filter (first A)
  have mem (q : Site) : q ∈ B ↔ first A q :=
    Finset.mem_filter.trans ⟨fun g => g.2,fun g => ⟨g.1,g⟩⟩
  have b : B.Nonempty := by
    obtain ⟨p,hp⟩ := ne
    exact ⟨p,(mem p).mpr hp⟩
  obtain ⟨a,ua,top⟩ := B.exists_max_image Prod.snd b
  by_cases s : 0 < a.2
  · have fa := (mem a).mp ua
    refine ⟨a,fa,?_⟩
    intro q fq
    have t := top q ((mem q).mpr fq)
    have g := h a fa
    have j := h q fq
    unfold can at *
    unfold dst
    split <;> omega
  · obtain ⟨b',ub,bot⟩ := B.exists_min_image Prod.snd b
    refine ⟨b',(mem b').mp ub,?_⟩
    intro q fq
    have t := top q ((mem q).mpr fq)
    have u := bot q ((mem q).mpr fq)
    unfold can dst
    split <;> omega

theorem fits.erase (good : ∀ q, first A q → can (dst p.2) q.2) :
    fits (A.erase p) (dst p.2) := by
  intro q hq
  by_cases e : near p.2 q.2
  · unfold near at e
    unfold can dst
    split <;> omega
  apply good
  refine ⟨Finset.mem_of_mem_erase hq.1,?_⟩
  intro r hr neq
  by_cases u : r = p
  · subst r
    exact fun a => False.elim (e a.symm)
  exact hq.2 r (Finset.mem_erase.mpr ⟨u,hr⟩) neq

theorem order_exists (ha : ∀ a ∈ A, parity a) (h : fits A x) :
    ∃ l : List Site, l.toFinset = A ∧ ordered l ∧ chain x (labels l) := by
  induction A using Finset.strongInductionOn generalizing x with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with hA|hA
    · subst A
      exact ⟨[],rfl,Pairwise.nil,trivial⟩
    obtain ⟨p,hp,good⟩ := old_choices h (first.exists ha hA)
    obtain ⟨l,hl,ord,ch⟩ := ih (A.erase p) (Finset.erase_ssubset hp.1)
      (fun a u => ha a (Finset.mem_of_mem_erase u)) (fits.erase good)
    refine ⟨p::l,by rw [toFinset_cons,hl,Finset.insert_erase hp.1],
      pairwise_cons.mpr ⟨?_,ord⟩,h p hp,ch⟩
    intro q hq
    have u := mem_toFinset.mpr hq
    rw [hl,Finset.mem_erase] at u
    exact hp.2 q u.2 u.1

/-- To reach a row further out, a chain must pass through a neighbor. -/
def blocked (z y : ℤ) : Prop := (0 < z ∧ y < z) ∨ (z < -1 ∧ z < y)

theorem blocked.step {u : ℤ} (h : blocked z y) (e : ¬near y z)
    (a : can (dst y) u) : blocked z u := by
  unfold can dst at a
  unfold near at e
  unfold blocked at *
  split at a <;> omega

theorem no_skip (h : ordered (p::l)) (v : chain (dst p.2) (labels l))
    (f : first (p::l).toFinset q) (e : blocked q.2 p.2) : False := by
  induction l generalizing p with
  | nil =>
    obtain rfl : q = p := by simpa using f.1
    unfold blocked at e
    omega
  | cons a l ih =>
    have ne : q ≠ p := by
      rintro rfl
      unfold blocked at e
      omega
    have u := (mem_cons.mp (mem_toFinset.mp f.1)).resolve_left ne
    have a := (pairwise_cons.mp h).1 q u
    have b := f.2 p (by simp) (Ne.symm ne)
    have far : ¬near p.2 q.2 := fun g => Nat.lt_asymm (a g) (b g.symm)
    exact ih (pairwise_cons.mp h).2 v.2
        ⟨mem_toFinset.mpr u,fun r hr => f.2 r (mem_toFinset.mpr
          (mem_cons_of_mem _ (mem_toFinset.mp hr)))⟩ (e.step far v.1)

theorem common_head {u v : ℤ} (a : ordered (p::l)) (b : ordered (q::t))
    (c : chain u (labels (p::l))) (d : chain v (labels (q::t)))
    (eq : (p::l).toFinset = (q::t).toFinset) : p = q := by
  have fp := a.head
  have fq := b.head
  rw [← eq] at fq
  by_contra ne
  have w := fp.2 q fq.1 (Ne.symm ne)
  have j := fq.2 p fp.1 ne
  have far : ¬near p.2 q.2 := fun g => Nat.lt_asymm (w g) (j g.symm)
  have dich : blocked q.2 p.2 ∨ blocked p.2 q.2 := by
    unfold near at far
    unfold blocked
    omega
  rcases dich with e|e
  · exact no_skip a c.2 fq e
  rw [eq] at fp
  exact no_skip b d.2 fp e

theorem order_unique (a : ordered l) (b : ordered t)
    (c : chain x (labels l)) (d : chain x (labels t)) (eq : l.toFinset = t.toFinset) :
    l = t := by
  induction l generalizing t x with
  | nil =>
    have h := toFinset_card_of_nodup b.nodup
    rw [← eq] at h
    exact (length_eq_zero_iff.mp h.symm).symm
  | cons p l ih =>
    cases t with
    | nil => simp at eq
    | cons q t =>
      obtain rfl := common_head a b c d eq
      have erase := congrArg (fun s : Shape => s.erase p) eq
      have aa : p ∉ l.toFinset := by simpa using (nodup_cons.mp a.nodup).1
      have bb : p ∉ t.toFinset := by simpa using (nodup_cons.mp b.nodup).1
      simp only [toFinset_cons,Finset.erase_insert aa,Finset.erase_insert bb] at erase
      exact congrArg (List.cons p) (ih (pairwise_cons.mp a).2 (pairwise_cons.mp b).2 c.2 d.2 erase)

end DirectedAnimals.Acute
