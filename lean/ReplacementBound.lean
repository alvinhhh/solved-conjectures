import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image

noncomputable section
namespace ReplacementPF
open Finset

variable {ι : Type*}

/-- Each remote region has two sides. Each side includes its base and its leaf. -/
def twin (x : ι × Bool) : ι × Bool := (x.1, !x.2)

private theorem twin_twice (x : ι × Bool) : twin (twin x) = x := by
  simp [twin]

/-- The consequences required of a feasible response. The budget counts a side
only once even when the algorithm places centers at both of its sites. -/
structure RemoteState (R : Finset ι) (N : ℕ) where
  occupied : Finset (ι × Bool)
  active : Finset (ι × Bool)
  targetSlots : ℕ
  remote : ∀ x ∈ occupied, x.1 ∈ R
  served : active ⊆ occupied
  covers : ∀ x : ι × Bool, x.1 ∈ R → x ∈ occupied ∨ twin x ∈ occupied
  budget : occupied.card + targetSlots ≤ R.card + N / 2

namespace RemoteState

variable {R : Finset ι} {N : ℕ} (s : RemoteState R N)

/-- A vacant side whose twin has already been activated. -/
def pending (x : ι × Bool) : Prop := x ∉ s.occupied ∧ twin x ∈ s.active

def invariant : Prop := ∀ x y, s.pending x → s.pending y → x = y

/-- Give every pending side priority over an untouched region. -/
structure Pick (p : ι × Bool) : Prop where
  region : p.1 ∈ R
  vacant : p ∉ s.occupied
  priority : ∀ x, s.pending x → x = p

theorem initial (h : s.active = ∅) : s.invariant := by
  intro x y hx _
  have hmem := hx.2
  simp [h] at hmem

theorem available (hR : R.card = 2 * N) (ht : s.active.card < N)
    (hi : s.invariant) : ∃ p, s.Pick p := by
  by_cases h : ∃ p, s.pending p
  · obtain ⟨p, hp⟩ := h
    exact ⟨p, s.remote (twin p) (s.served hp.2), hp.1, fun x hx => hi x p hx hp⟩
  · have hlt : s.occupied.card < (R ×ˢ ({false, true} : Finset Bool)).card := by
      rw [card_product, show ({false, true} : Finset Bool).card = 2 by simp]
      have := s.budget
      omega
    obtain ⟨p, hp, hv⟩ := exists_mem_notMem_of_card_lt_card hlt
    exact ⟨p, (mem_product.mp hp).1, hv, fun x hx => (h ⟨x, hx⟩).elim⟩

variable {s} {p : ι × Bool}

theorem Pick.fresh (hp : s.Pick p) : p ∉ s.active :=
  fun ha => hp.vacant (s.served ha)

theorem Pick.untouched (hp : s.Pick p) (h : ¬ ∃ x, s.pending x) :
    p ∉ s.active ∧ twin p ∉ s.active :=
  ⟨hp.fresh, fun ha => h ⟨p, hp.vacant, ha⟩⟩

variable [DecidableEq ι]

/-- After filling the selected side, every pending vacancy is newly created. -/
private theorem pending_lost (hp : s.Pick p) (u : RemoteState R N)
    (ha : u.active = insert p s.active) {x : ι × Bool} (hx : u.pending x) :
    x ∈ s.occupied \ u.occupied := by
  refine mem_sdiff.mpr ⟨?_, hx.1⟩
  have hmem := hx.2
  rw [ha, mem_insert] at hmem
  rcases hmem with he | ho
  · have hr : x.1 ∈ R := by
      change (twin x).1 ∈ R
      rw [he]
      exact hp.region
    exact (s.covers x hr).resolve_right (he.symm ▸ hp.vacant)
  · by_contra hv
    have he := hp.priority x ⟨hv, ho⟩
    exact hx.1 (u.served (ha.symm ▸ mem_insert.mpr (Or.inl he)))

theorem Pick.advance (hp : s.Pick p) (u : RemoteState R N)
    (ha : u.active = insert p s.active) (hl : (s.occupied \ u.occupied).card ≤ 1) :
    u.invariant ∧ u.active.card = s.active.card + 1 := by
  refine ⟨?_, ha ▸ ?_⟩
  · intro x y hx hy
    exact card_le_one.mp hl x (pending_lost hp u ha hx) y (pending_lost hp u ha hy)
  · exact card_insert_of_notMem hp.fresh

variable (s)

private theorem pairs_covered :
    2 * R.card ≤ (s.occupied ∪ s.occupied.image twin).card := by
  have h : R ×ˢ ({false, true} : Finset Bool) ⊆ s.occupied ∪ s.occupied.image twin := by
    intro x hx
    apply mem_union.mpr
    exact (s.covers x (mem_product.mp hx).1).imp_right
      (fun ht => mem_image.mpr ⟨twin x, ht, twin_twice x⟩)
  have hc := card_le_card h
  rw [card_product, show ({false, true} : Finset Bool).card = 2 by simp, Nat.mul_comm] at hc
  exact hc

private theorem active_outside_double (hi : s.invariant) :
    (s.active \ (s.occupied ∩ s.occupied.image twin)).card ≤ 1 := by
  have h : ∀ x ∈ s.active \ (s.occupied ∩ s.occupied.image twin), s.pending (twin x) := by
    intro x hx
    obtain ⟨ha, hn⟩ := mem_sdiff.mp hx
    exact ⟨fun ht => hn (mem_inter.mpr ⟨s.served ha,
      mem_image.mpr ⟨twin x, ht, twin_twice x⟩⟩), by rwa [twin_twice]⟩
  apply card_le_one.mpr
  intro x hx y hy
  have he := congrArg twin (hi _ _ (h x hx) (h y hy))
  rwa [twin_twice, twin_twice] at he

/-- The union with the flipped occupied set covers all sides. Its intersection
counts both sides of each doubly occupied pair and misses at most one activation. -/
theorem target_bound (hi : s.invariant) (heven : s.active.card % 2 = 0) :
    s.targetSlots ≤ (N - s.active.card) / 2 := by
  have hu := s.pairs_covered
  have hd := s.active_outside_double hi
  have hc := card_union_add_card_inter s.occupied (s.occupied.image twin)
  have him : (s.occupied.image twin).card ≤ s.occupied.card := card_image_le
  have hs := card_sdiff_add_card_inter s.active (s.occupied ∩ s.occupied.image twin)
  have hl : (s.active ∩ (s.occupied ∩ s.occupied.image twin)).card ≤
      (s.occupied ∩ s.occupied.image twin).card := card_le_card inter_subset_right
  have hb := s.budget
  omega

variable {Site : Type*} (loc : Site → Option (ι × Bool)) (C : Finset Site)

/-- A site maps to its remote side, or to none in the target region. -/
def targetCenters : Finset Site := C.filter fun z => loc z = none

def Projects (O : Finset (ι × Bool)) : Prop :=
  ∀ x, x ∈ O ↔ ∃ z ∈ C, loc z = some x

variable [DecidableEq Site] {loc C} {D : Finset Site}

theorem projection_budget {O : Finset (ι × Bool)} (h : Projects loc C O) :
    O.card + (targetCenters loc C).card ≤ C.card := by
  have hs : O.image some ⊆ (C \ targetCenters loc C).image loc := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨z, hz, he⟩ := (h y).mp hy
    refine mem_image.mpr ⟨z, mem_sdiff.mpr ⟨hz, ?_⟩, he⟩
    intro ht
    have hn := (mem_filter.mp ht).2
    simp [he] at hn
  have hl := card_le_card hs
  rw [card_image_of_injective _ (fun _ _ => Option.some.inj)] at hl
  have hb := card_sdiff_add_card_eq_card (show targetCenters loc C ⊆ C from filter_subset _ _)
  exact (Nat.add_le_add_right (hl.trans card_image_le) _).trans hb.le

private theorem lost_witness {O P : Finset (ι × Bool)}
    (hC : Projects loc C O) (hD : Projects loc D P) {x : ι × Bool} (hx : x ∈ O \ P) :
    ∃ z ∈ C \ D, loc z = some x := by
  obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
  obtain ⟨z, hz, he⟩ := (hC x).mp hx
  exact ⟨z, mem_sdiff.mpr ⟨hz, fun hd => hn ((hD x).mpr ⟨z, hd, he⟩)⟩, he⟩

variable {s}

/-- Every opened center must serve the newly activated side. Equal cardinalities
also bound the number of lost occupied sides, even with redundant centers. -/
theorem Pick.exchange (hp : s.Pick p) (u : RemoteState R N)
    (ha : u.active = insert p s.active)
    (hC : Projects loc C s.occupied) (hD : Projects loc D u.occupied)
    (hk : C.card = D.card) (hr : (D \ C).card ≤ 1) :
    (∀ z ∈ D \ C, loc z = some p) ∧ targetCenters loc D ⊆ targetCenters loc C ∧
      u.invariant ∧ u.active.card = s.active.card + 1 := by
  have ha' : p ∈ u.active := by rw [ha]; exact mem_insert_self _ _
  obtain ⟨z, hz, he⟩ := lost_witness hD hC (mem_sdiff.mpr ⟨u.served ha', hp.vacant⟩)
  have forced : ∀ w ∈ D \ C, loc w = some p := by
    intro w hw
    rw [card_le_one.mp hr w hw z hz, he]
  refine ⟨forced, ?_, hp.advance u ha ?_⟩
  · intro w hw
    obtain ⟨hd, hn⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨?_, hn⟩
    by_contra hnC
    have he' := forced w (mem_sdiff.mpr ⟨hd, hnC⟩)
    rw [hn] at he'
    contradiction
  · have hl : (C \ D).card ≤ 1 := by
      have h₁ := card_sdiff_add_card_inter C D
      have h₂ := card_sdiff_add_card_inter D C
      rw [inter_comm] at h₂
      omega
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨v, hv, hvx⟩ := lost_witness hC hD hx
    obtain ⟨w, hw, hwy⟩ := lost_witness hC hD hy
    rw [card_le_one.mp hl v hv w hw, hwy] at hvx
    exact Option.some.inj hvx.symm

/-- For any response sequence obeying the coverage and exchange conditions,
the strategy can continue up to N, and every even prefix satisfies the target
bound for the actual centers. No assumption on the order of target deletions
is needed. -/
theorem prefix_bounds (hR : R.card = 2 * N) (t : ℕ)
    (states : ℕ → RemoteState R N) (centers : ℕ → Finset Site)
    (start : (states 0).active = ∅)
    (project : ∀ j ≤ t, Projects loc (centers j) (states j).occupied)
    (count : ∀ j ≤ t, (centers j).card = R.card + N / 2)
    (step : ∀ j < t, (centers (j+1) \ centers j).card ≤ 1 ∧
      ∃ p, (states j).Pick p ∧ (states (j+1)).active = insert p (states j).active) :
    ∀ j ≤ t, (states j).active.card = j ∧ (states j).invariant ∧
      (j < N → ∃ p, (states j).Pick p) ∧
      (∀ i ≤ j, targetCenters loc (centers j) ⊆ targetCenters loc (centers i)) ∧
      (j % 2 = 0 → (targetCenters loc (centers j)).card ≤ (N - j) / 2) := by
  have aux : ∀ j ≤ t, (states j).active.card = j ∧ (states j).invariant ∧
      ∀ i ≤ j, targetCenters loc (centers j) ⊆ targetCenters loc (centers i) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨by rw [start, card_empty], (states 0).initial start, ?_⟩
      intro i hi
      rw [Nat.eq_zero_of_le_zero hi]
    | succ j ih =>
      have hj' : j ≤ t := Nat.le_of_succ_le hj
      obtain ⟨hc, _, hs⟩ := ih hj'
      obtain ⟨hr, p, hp, ha⟩ := step j hj
      obtain ⟨_, hsub, hinv, hcard⟩ := hp.exchange (states (j+1)) ha
        (project j hj') (project (j+1) hj)
        ((count j hj').trans (count (j+1) hj).symm) hr
      refine ⟨by rw [hcard, hc], hinv, ?_⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · exact Finset.Subset.refl _
      · exact hsub.trans (hs i (Nat.le_of_lt_succ hlt))
  intro j hj
  obtain ⟨hc, hi, hs⟩ := aux j hj
  refine ⟨hc, hi, fun hjN => (states j).available hR (by rwa [hc]) hi, hs, ?_⟩
  intro he
  let u : RemoteState R N := { states j with
    targetSlots := (targetCenters loc (centers j)).card
    budget := (projection_budget (project j hj)).trans (count j hj).le }
  have hu : u.active.card = j := hc
  have hb := u.target_bound hi (by rwa [hu])
  rw [hu] at hb
  exact hb

end RemoteState

#print axioms RemoteState.initial
#print axioms RemoteState.available
#print axioms RemoteState.Pick.fresh
#print axioms RemoteState.Pick.untouched
#print axioms RemoteState.Pick.advance
#print axioms RemoteState.target_bound
#print axioms RemoteState.projection_budget
#print axioms RemoteState.Pick.exchange
#print axioms RemoteState.prefix_bounds
end ReplacementPF
end

/-!
Finite thinning for the replacement lower bound, Step 4.

Read X as all target sites and d as the natural graph distance cut off at R + 2.
Only the unique short minimum property of that distance is used. The copy
certificate supplies this property and the half-set covering condition. The
response relation abstracts success through a whole block of deletions.
Neither the graph construction nor the remote-site argument is assumed proved
here. Centers need never belong to the current population.
-/

noncomputable section
namespace ReplacementPF

variable {X : Type*} [DecidableEq X]

/-- A minimum of value at most R is attained at most once in Q. -/
def UniqueShortMin (d : X → X → ℕ) (R : ℕ) (Q : Finset X) : Prop :=
  ∀ c u v, u ∈ Q → v ∈ Q → d c u ≤ R →
    (∀ w ∈ Q, d c u ≤ d c w) → d c v = d c u → v = u

/-- Restrictions allowed by the given child relation. -/
def Restriction (child : Finset X → Finset X → Prop) (Q B : Finset X) : Prop :=
  child Q B ∧ B ⊂ Q ∧ B.Nonempty ∧ B.card % 2 = 0

/-- The depth counts the remaining restrictions. A leaf consists of a single edge. -/
def CopyTree (d : X → X → ℕ) (R : ℕ) (child : Finset X → Finset X → Prop) :
    ℕ → Finset X → Prop
  | 0, Q => Q.Nonempty ∧ Q.card % 2 = 0 ∧ UniqueShortMin d R Q ∧
      ∃ u v, Q = {u, v} ∧ u ≠ v ∧ d u v = 1
  | n + 1, Q => Q.Nonempty ∧ Q.card % 2 = 0 ∧ UniqueShortMin d R Q ∧
      ∀ U ⊆ Q, Q.card ≤ U.card * 2 →
        ∃ B, Restriction child Q B ∧ B ⊆ U ∧ CopyTree d R child n B

/-- S can include all reachable successful states. For each chosen child it
suffices that one response is available, even if it depends on the child. -/
structure Survival (child S : Finset X → Finset X → Prop) : Prop where
  bound : ∀ {Q C}, S Q C → C.card * 2 ≤ Q.card
  reply : ∀ {Q C B}, S Q C → Restriction child Q B → ∃ D ⊆ C, S B D

/-- A play records exactly n restrictions and the nested responses. -/
inductive Play (child S : Finset X → Finset X → Prop) :
    ℕ → Finset X → Finset X → Finset X → Finset X → Prop where
  | stop {Q C} : S Q C → Play child S 0 Q C Q C
  | step {n Q C B D F E} : S Q C → Restriction child Q B → D ⊆ C →
      Play child S n B D F E → Play child S (n + 1) Q C F E

variable {d : X → X → ℕ} {R n i : ℕ} {Q C : Finset X}
    {child S : Finset X → Finset X → Prop}

private def Far (d : X → X → ℕ) (i : ℕ) (Q C : Finset X) : Prop :=
  ∀ c ∈ C, ∀ u ∈ Q, i ≤ d c u

/-- Centers farther than i have no effect. For each other center project to
one vertex at distance at most i. The lower bound makes it a minimum. -/
private theorem unmarked_half (hne : Q.Nonempty) (hmin : UniqueShortMin d R Q)
    (hi : i ≤ R) (hfar : Far d i Q C) (hcard : C.card * 2 ≤ Q.card) :
    ∃ U ⊆ Q, Q.card ≤ U.card * 2 ∧ Far d (i + 1) U C := by
  classical
  let near := fun c => ∃ u ∈ Q, d c u ≤ i
  let project := fun c => if h : near c then Classical.choose h else hne.choose
  let A := C.filter near
  let M := A.image project
  have spec (c : X) (hc : near c) : project c ∈ Q ∧ d c (project c) ≤ i := by
    unfold project
    split
    · exact Classical.choose_spec hc
    · contradiction
  have sub : M ⊆ Q := by
    intro u hu
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
    exact (spec c (Finset.mem_filter.mp hc).2).1
  have small : M.card ≤ C.card :=
    Finset.card_image_le.trans (Finset.card_filter_le _ _)
  refine ⟨Q \ M, Finset.sdiff_subset, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset sub]
    omega
  · intro c hc u hu
    obtain ⟨huQ, huM⟩ := Finset.mem_sdiff.mp hu
    by_contra h
    have hu' : d c u ≤ i := by omega
    have hn : near c := ⟨u, huQ, hu'⟩
    obtain ⟨hpQ, hp⟩ := spec c hn
    have eq : u = project c := by
      apply hmin c (project c) u hpQ huQ (hp.trans hi)
      · exact fun w hw => hp.trans (hfar c hc w hw)
      · exact le_antisymm (hu'.trans (hfar c hc _ hpQ)) (hp.trans (hfar c hc _ huQ))
    exact huM (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hn⟩, eq.symm⟩)

private theorem thin (hs : Survival child S) (ht : CopyTree d R child n Q)
    (hc : S Q C) (hdepth : i + n = R) (hfar : Far d i Q C) :
    ∃ u v D, Play child S n Q C {u, v} D ∧ S {u, v} D ∧ D ⊆ C ∧
      u ≠ v ∧ d u v = 1 ∧ Far d R {u, v} D := by
  induction n generalizing Q C i with
  | zero =>
    rw [CopyTree] at ht
    obtain ⟨_, _, _, u, v, rfl, huv, he⟩ := ht
    have hi : i = R := by omega
    subst i
    exact ⟨u, v, C, .stop hc, hc, Finset.Subset.refl _, huv, he, hfar⟩
  | succ n ih =>
    rw [CopyTree] at ht
    obtain ⟨hne, _, hmin, cover⟩ := ht
    obtain ⟨U, sub, half, far⟩ :=
      unmarked_half hne hmin (by omega : i ≤ R) hfar (hs.bound hc)
    obtain ⟨B, move, inside, tree⟩ := cover U sub half
    obtain ⟨D, smaller, next⟩ := hs.reply hc move
    have lift : Far d (i + 1) B D :=
      fun c hcd u hub => far c (smaller hcd) u (inside hub)
    obtain ⟨u, v, E, play, last, nested, huv, he, dist⟩ :=
      ih tree next (by omega : (i + 1) + n = R) lift
    exact ⟨u, v, E, .step hc move smaller play, last,
      fun _ h => smaller (nested h), huv, he, dist⟩

/-- From any surviving root state a legal play of length R ends at an
adjacent pair whose two members are each at least R from every remaining
target center. The distance convention is center first. -/
theorem force_terminal_pair (ht : CopyTree d R child R Q)
    (hs : Survival child S) (hc : S Q C) :
    ∃ u v D, Play child S R Q C {u, v} D ∧ S {u, v} D ∧ D ⊆ C ∧
      u ≠ v ∧ d u v = 1 ∧ ∀ c ∈ D, R ≤ d c u ∧ R ≤ d c v := by
  obtain ⟨u, v, D, play, last, sub, huv, he, far⟩ :=
    thin hs ht hc (Nat.zero_add R) (fun _ _ _ _ => Nat.zero_le _)
  exact ⟨u, v, D, play, last, sub, huv, he, fun c h =>
    ⟨far c h u (by simp), far c h v (by simp)⟩⟩

#print axioms force_terminal_pair

end ReplacementPF
end
