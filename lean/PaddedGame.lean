import ClusterPlay
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! A finite set of extra sites and finitely many distinct voter copies. -/

noncomputable section
namespace FiveCenters.Padded

open scoped Classical

abbrev Base (t : ℕ) := Sum Pt (Fin t)
abbrev Person (t : ℕ) := Base t × ℕ

variable {t : ℕ}

def root (y : Base t) : Person t := (y, 0)
def ok (m : ℕ) : Base t → Prop := Sum.elim (Valid m) (fun _ => True)
def site (m : ℕ) : Base t → Prop := Sum.elim (Site m) (fun _ => True)
def legal (m H : ℕ) (v : Person t) := ok m v.1 ∧ v.2 ≤ H

def span (m : ℕ) := 2 * far m
def scale (m : ℕ) := m + 1

def delta (m : ℕ) : Base t → Base t → ℕ
  | .inl x, .inl y => d m x y
  | .inr i, .inr j => if i = j then 0 else span m + 1
  | _, _ => span m + 1

def dist (m : ℕ) (v w : Person t) :=
  max (scale m * delta m v.1 w.1) (if v.2 = w.2 then 0 else 1)
def cost (m : ℕ) (v : Person t) (y : Base t) := dist m v (root y)

def pad (t : ℕ) : Finset (Base t) := Finset.univ.image Sum.inr
def embed (t : ℕ) (C : Finset Pt) : Finset (Base t) := C.image Sum.inl ∪ pad t
def q (n : ℕ) := (n + 4) / 5

def tally {α : Type*} (V : List α) (P : α → Prop) : ℕ :=
  (V.filter (fun v => decide (P v))).length
def onLeft (P : Pt → Prop) (v : Person t) := Sum.elim P (fun _ => False) v.1

def WantsK (m : ℕ) (A : ℝ) (E : Finset (Base t)) (y : Base t) (v : Person t) :=
  ∀ z ∈ E, A * (cost m v y : ℝ) < cost m v z
def FairK (m : ℕ) (A : ℝ) (U : List (Person t)) (E : Finset (Base t)) :=
  ∀ y, site m y → (5 + t) * tally U (WantsK m A E y) < U.length
def InsideK (m : ℕ) (T : Finset (Base t)) (y : Base t) (r : ℕ) (v : Person t) :=
  cost m v y ≤ r ∧ ∀ z ∈ T, z ≠ y → r < cost m v z
def ProtectedK (m : ℕ) (U : List (Person t)) (T : Finset (Base t)) (y : Base t) :=
  ∃ r, U.length ≤ (5 + t) * tally U (InsideK m T y r)
def RetainsK (m : ℕ) (U : List (Person t)) (T E : Finset (Base t)) :=
  ∀ y ∈ T, ProtectedK m U T y → y ∈ E
def UpdateK (m : ℕ) (A : ℝ) (U : List (Person t)) (C E : Finset (Base t)) :=
  E = C ∨ (¬ FairK m A U C ∧ ∃ y, site m y ∧ E ⊆ insert y C ∧ RetainsK m U (insert y C) E)

def Admissible (m : ℕ) (A : ℝ) (U : List (Person t)) (E : Finset (Base t)) :=
  E.card = 5 + t ∧ (∀ y ∈ E, site m y) ∧ FairK m A U E

/-- A finite adversarial strategy. Every inserted point must be new. -/
inductive DefeatK (m H : ℕ) (A : ℝ)
    (rule : List (Person t) → Finset (Base t) → Finset (Base t) → Prop) :
    List (Person t) → Finset (Base t) → Prop where
  | loss {U E} (bad : ¬ Admissible m A U E) : DefeatK m H A rule U E
  | insert {U E} (p : Person t) (valid : legal m H p) (fresh : p ∉ U)
      (all : ∀ F, rule (p :: U) E F → DefeatK m H A rule (p :: U) F) :
      DefeatK m H A rule U E

def Safe (m H : ℕ) (A : ℝ) (U : List (Person t)) (E : Finset (Base t)) :=
  ¬ DefeatK m H A (UpdateK m A) U E

structure Rep (m : ℕ) (V : List Pt) (U : List (Person t)) : Prop where
  nonempty : 0 < V.length
  valid : ∀ p ∈ V, Valid m p
  good : ∀ v ∈ U, legal m U.length v
  distinct : U.Nodup
  len : U.length = V.length + t * q V.length
  left : ∀ P : Pt → Prop, tally U (onLeft P) = cnt V P
  right : ∀ j : Fin t, tally U (fun v => v.1 = Sum.inr j) = q V.length

def initial (t : ℕ) : List (Person t) :=
  (seeds.map (fun p => root (t := t) (.inl p))) ++
    ((Finset.univ : Finset (Fin t)).toList.map (fun i => root (t := t) (.inr i)))

end FiveCenters.Padded
end

/-! Counting identities and extending a committee by the compulsory sites. -/

noncomputable section
namespace FiveCenters.Padded

open scoped Classical

variable {t m H : ℕ} {A : ℝ} {U : List (Person t)} {E : Finset (Base t)}

theorem tally_cons {α : Type*} (v : α) (L : List α) (P : α → Prop) :
    tally (v :: L) P = tally L P + if P v then 1 else 0 := by
  by_cases h : P v <;> simp [tally,h]

theorem tally_append {α : Type*} (V W : List α) (P : α → Prop) :
    tally (V ++ W) P = tally V P + tally W P := by
  simp [tally]

theorem tally_mono {α : Type*} {L : List α} {P Q : α → Prop}
    (h : ∀ v ∈ L, P v → Q v) : tally L P ≤ tally L Q := by
  induction L with
  | nil => exact le_rfl
  | cons x xs ih =>
    have hm := h x (by simp)
    have hh := ih (fun v hv => h v (by simp [hv]))
    rw [tally_cons, tally_cons]
    split_ifs <;> first | omega | tauto

theorem tally_congr {α : Type*} {L : List α} {P Q : α → Prop}
    (h : ∀ v ∈ L, P v ↔ Q v) : tally L P = tally L Q :=
  le_antisymm (tally_mono fun v hv => (h v hv).mp) (tally_mono fun v hv => (h v hv).mpr)

theorem tally_zero {α : Type*} {L : List α} {P : α → Prop}
    (h : ∀ v ∈ L, ¬ P v) : tally L P = 0 := by
  have hz : tally L P ≤ tally L (fun _ => False) := tally_mono h
  simpa [tally] using hz

theorem site_ok {y : Base t} (hy : site m y) : ok m y := by
  cases y with
  | inl x => cases x <;> simp_all [ok, site, Site, Valid]
  | inr j => trivial

@[simp] theorem embed_left {p : Pt} {C : Finset Pt} :
    Sum.inl p ∈ embed t C ↔ p ∈ C := by simp [embed, pad]

@[simp] theorem embed_right {j : Fin t} {C : Finset Pt} :
    Sum.inr j ∈ embed t C := by simp [embed, pad]

theorem embed_card (t : ℕ) (C : Finset Pt) : (embed t C).card = C.card + t := by
  have hd : Disjoint (C.image (Sum.inl : Pt → Base t)) (pad t) := by
    apply Finset.disjoint_left.mpr
    rintro x hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    simp [pad]
  rw [embed, Finset.card_union_of_disjoint hd, pad, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]
  simp

theorem embed_insert (t : ℕ) (C : Finset Pt) (p : Pt) :
    embed t (insert p C) = insert (Sum.inl p) (embed t C) := by
  ext y
  cases y <;> simp

theorem quota_equiv (t n s : ℕ) :
    (5 + t) * s < n + t * q n ↔ 5 * s < n := by
  rw [Nat.add_mul]
  constructor
  · intro h
    by_contra! hn
    have hq : q n ≤ s := by unfold q; omega
    exact h.not_ge (Nat.add_le_add hn (Nat.mul_le_mul_left t hq))
  · intro h
    have hq : s ≤ q n := by unfold q; omega
    exact Nat.add_lt_add_of_lt_of_le h (Nat.mul_le_mul_left t hq)

theorem Safe.admissible (h : Safe m H A U E) : Admissible m A U E :=
  Classical.byContradiction (fun bad => h (.loss bad))

theorem Safe.next (h : Safe m H A U E) {v : Person t} (hv : legal m H v) (hf : v ∉ U) :
    ∃ F, Safe m H A (v :: U) F ∧ UpdateK m A (v :: U) E F := by
  by_contra hn
  exact h (.insert v hv hf (fun F hu => Classical.byContradiction (fun hF => hn ⟨F,hF,hu⟩)))

theorem Safe.quiet (h : Safe m H A U E) {v : Person t} (hv : legal m H v) (hf : v ∉ U)
    (ha : FairK m A (v :: U) E) : Safe m H A (v :: U) E := by
  obtain ⟨F, hs, rfl | ⟨hbad, _⟩⟩ := h.next hv hf
  · exact hs
  · exact (hbad ha).elim

#print axioms embed_card
#print axioms quota_equiv
#print axioms Safe.next

end FiveCenters.Padded
end

/-! The extended metric is the maximum of the scaled base distance and
the discrete distance between copy indices. -/
noncomputable section
namespace FiveCenters.Padded

theorem d_span {m : ℕ} {p q : Pt} (hp : Valid m p) (hq : Valid m q) :
    d m p q ≤ span m := by
  have h := d_triangle hp (show Valid m .b from trivial) hq
  have hl : d m p .b ≤ far m := by cases p <;> simp [d]
  have hr : d m .b q ≤ far m := by cases q <;> simp [d]
  rw [span, two_mul]
  exact h.trans (Nat.add_le_add hl hr)

private theorem delta_zero {t m : ℕ} (p q : Base t) : delta m p q = 0 ↔ p = q := by
  cases p <;> cases q <;> simp [delta, d_zero]

private theorem delta_symm {t m : ℕ} (p q : Base t) : delta m p q = delta m q p := by
  cases p <;> cases q <;> simp [delta, d_symm, eq_comm]

private theorem delta_tri {t m : ℕ} {p q r : Base t}
    (hp : ok m p) (hq : ok m q) (hr : ok m r) :
    delta m p r ≤ delta m p q + delta m q r := by
  cases p <;> cases q <;> cases r <;> simp only [delta]
  · exact d_triangle hp hq hr
  · exact Nat.le_add_left _ _
  · exact (d_span hp hr).trans (by omega)
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _
  · split <;> omega
  · exact Nat.le_add_left _ _
  · split_ifs <;> omega

theorem dist_zero {t m : ℕ} (p q : Person t) : dist m p q = 0 ↔ p = q := by
  simp [dist, scale, delta_zero, Prod.ext_iff]

theorem dist_symm {t m : ℕ} (p q : Person t) : dist m p q = dist m q p := by
  simp only [dist, delta_symm, eq_comm]

theorem dist_tri {t m H : ℕ} {p q r : Person t}
    (hp : legal m H p) (hq : legal m H q) (hr : legal m H r) :
    dist m p r ≤ dist m p q + dist m q r := by
  have h := Nat.mul_le_mul_left (scale m) (delta_tri hp.1 hq.1 hr.1)
  rw [Nat.mul_add] at h
  unfold dist
  apply max_le
  · exact h.trans (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))
  · refine le_trans ?_ (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))
    split_ifs <;> omega

theorem legal_finite (t m H : ℕ) : Set.Finite {p : Person t | legal m H p} := by
  let := (valid_finite m).fintype
  let f : ({x : Pt | Valid m x} ⊕ Fin t) × Fin (H + 1) → Person t :=
    fun u => (u.1.map Subtype.val id, u.2.val)
  refine (Set.finite_range f).subset ?_
  rintro ⟨x, i⟩ ⟨hx, hi⟩
  cases x with
  | inl y => exact ⟨(.inl ⟨y, hx⟩, ⟨i, Nat.lt_succ_of_le hi⟩), rfl⟩
  | inr j => exact ⟨(.inr j, ⟨i, Nat.lt_succ_of_le hi⟩), rfl⟩

#print axioms d_span
#print axioms dist_zero
#print axioms dist_symm
#print axioms dist_tri
#print axioms legal_finite

end FiveCenters.Padded
end

/-! Reactive deletion for a population of distinct voter copies. -/

noncomputable section
namespace FiveCenters.Padded

open scoped Classical

variable {t m n : ℕ} {U W : List (Person t)} {T D : Finset (Base t)} {y : Base t}

private theorem rules_perm (h : U.Perm W) (P : Person t → Prop) : tally U P = tally W P :=
  (h.filter _).length_eq

/-- Every voter appears once per occurrence, with a nearest site of its own choosing. -/
def NearestK (m : ℕ) (U : List (Person t)) (T : Finset (Base t))
    (L : List (Person t × Base t)) :=
  U.Perm (L.map Prod.fst) ∧
  ∀ e ∈ L, e.2 ∈ T ∧ ∀ z ∈ T, cost m e.1 e.2 ≤ cost m e.1 z

private theorem rules_load {L : List (Person t × Base t)} (h : NearestK m U T L)
    (hy : y ∈ T) (s : ℕ) :
    tally U (InsideK m T y s) ≤ tally (L.map Prod.snd) (fun z => z = y) := by
  obtain ⟨hU, hL⟩ := h
  rw [rules_perm hU]
  clear hU
  induction L with
  | nil => exact Nat.le_refl 0
  | cons e L ih =>
    obtain ⟨he, hnear⟩ := hL e List.mem_cons_self
    have forced : InsideK m T y s e.1 → e.2 = y := by
      intro hp
      by_contra hne
      exact (hp.2 _ he hne).not_ge ((hnear y hy).trans hp.1)
    rw [List.map_cons, List.map_cons, tally_cons, tally_cons]
    apply Nat.add_le_add (ih (fun f hf => hL f (List.mem_cons_of_mem _ hf)))
    split_ifs <;> first | omega | tauto

/-- Each omitted site may have a different assignment witnessing its low load. -/
theorem retains_lscK
    (drop : ∀ y ∈ T, y ∉ D → ∃ L, NearestK m U T L ∧
      (5 + t) * tally (L.map Prod.snd) (fun z => z = y) < U.length) :
    RetainsK m U T D := by
  rintro y hy ⟨s, hs⟩
  by_contra hmiss
  obtain ⟨L, hL, hsmall⟩ := drop y hy hmiss
  exact hsmall.not_ge (hs.trans (Nat.mul_le_mul_left (5 + t) (rules_load hL hy s)))

/-- The quota uses the original population size. Captures may tie or reuse a
site, and only omitted sites need a bound at strictly smaller radii. -/
inductive GCTraceK (m n : ℕ) (T D : Finset (Base t)) : List (Person t) → Prop where
  | stop {W : List (Person t)} (small : (5 + t) * W.length < n) : GCTraceK m n T D W
  | capture {W R L : List (Person t)} {a : Base t} {r : ℕ}
      (split : W.Perm (R ++ L)) (ha : a ∈ T) (kept : a ∈ D)
      (taken : ∀ v ∈ R, cost m v a ≤ r)
      (earlier : ∀ y ∈ T, y ∉ D → ∀ s < r, (5 + t) * tally W (fun v => cost m v y ≤ s) < n)
      (rest : GCTraceK m n T D L) : GCTraceK m n T D W

private theorem rules_omitted (h : GCTraceK m n T D W) (hy : y ∈ T) (hmiss : y ∉ D)
    (s : ℕ) : (5 + t) * tally W (InsideK m T y s) < n := by
  induction h with
  | @stop W small =>
    have bound : tally W (InsideK m T y s) ≤ W.length := List.length_filter_le _ _
    exact lt_of_le_of_lt (Nat.mul_le_mul_left (5 + t) bound) small
  | @capture W R L a r split ha kept taken earlier _ ih =>
    by_cases hsr : s < r
    · have sub : tally W (InsideK m T y s) ≤ tally W (fun v => cost m v y ≤ s) :=
        tally_mono (fun _ _ hp => hp.1)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left (5 + t) sub) (earlier y hy hmiss s hsr)
    · have hne : a ≠ y := fun h => hmiss (h ▸ kept)
      have zero : tally R (InsideK m T y s) ≤ tally R (fun _ => False) := by
        apply tally_mono
        intro v hv hi
        exact (hi.2 a ha hne).not_ge ((taken v hv).trans (le_of_not_gt hsr))
      have empty : tally R (InsideK m T y s) = 0 := by
        simpa [tally] using zero
      rwa [rules_perm split, tally_append, empty, zero_add]

theorem retains_gcK (h : GCTraceK m U.length T D U) : RetainsK m U T D := by
  rintro y hy ⟨s, hs⟩
  by_contra hmiss
  exact (rules_omitted h hy hmiss s).not_ge hs

/-- The choice of deletion rule may change after each insertion. -/
def ReactiveK (m : ℕ) (A : ℝ) (U : List (Person t)) (C D : Finset (Base t)) : Prop :=
  D = C ∨ (¬ FairK m A U C ∧ ∃ y, site m y ∧ D ⊆ insert y C ∧
    ((∀ z ∈ insert y C, z ∉ D → ∃ L, NearestK m U (insert y C) L ∧
        (5 + t) * tally (L.map Prod.snd) (fun a => a = z) < U.length) ∨
      GCTraceK m U.length (insert y C) D U))

theorem reactive_updateK {A : ℝ} (U : List (Person t)) (C D : Finset (Base t))
    (h : ReactiveK m A U C D) : UpdateK m A U C D := by
  rcases h with eq | ⟨hf, y, hy, hs, hd⟩
  · exact Or.inl eq
  · exact Or.inr ⟨hf, y, hy, hs, hd.elim retains_lscK retains_gcK⟩

theorem defeat_reactive {t m H : ℕ} {A : ℝ} {U : List (Person t)} {C : Finset (Base t)}
    (h : DefeatK m H A (UpdateK m A) U C) : DefeatK m H A (ReactiveK m A) U C := by
  induction h with
  | loss bad => exact .loss bad
  | insert p valid fresh _ ih =>
    exact .insert p valid fresh (fun D hD => ih D (reactive_updateK _ _ D hD))

#print axioms retains_lscK
#print axioms retains_gcK
#print axioms reactive_updateK
#print axioms defeat_reactive

end FiveCenters.Padded
end
