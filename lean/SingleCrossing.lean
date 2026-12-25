import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Order.Interval.Set.Basic

/-!
# Reserving one candidate in a single-crossing profile

The candidate order points from earlier to later in the first ranking.
The voter order and the family of closed test intervals are arbitrary.
A block always has a nonempty interval, and beating an empty set is vacuous.
-/

namespace SingleCrossing

variable {V C : Type*} [LinearOrder V] [LinearOrder C]

/-- A strict ranking at each voter. A later candidate's pairwise wins persist to the right. -/
structure Profile (V C : Type*) [LinearOrder V] [LinearOrder C] where
  pref : V → C → C → Prop
  irrefl : ∀ i c, ¬ pref i c c
  trans : ∀ {i c d e}, pref i c d → pref i d e → pref i c e
  total : ∀ {i c d}, c ≠ d → pref i c d ∨ pref i d c
  right : ∀ {i j c d}, i ≤ j → c < d → pref i d c → pref j d c

variable (R : Profile V C) (W : V → V → Prop)

/-- The selected candidate belongs to the domain and beats all its other members. -/
def Top (i : V) (c : C) (D : Set C) : Prop :=
  c ∈ D ∧ ∀ d ∈ D, d ≠ c → R.pref i c d

def Beats (i : V) (c : C) (D : Set C) : Prop :=
  ∀ d ∈ D, R.pref i c d

def Blocks (c : C) (D : Set C) (s t : V) : Prop :=
  s ≤ t ∧ ∀ i, s ≤ i → i ≤ t → Beats R i c D

def Stable (D : Set C) : Prop :=
  ∀ c s t, W s t → ¬ Blocks R c D s t

/-- Candidates to the left of every fixed member. -/
def OpenLeft (B : Set C) (c : C) : Prop :=
  ∀ b ∈ B, c < b

/-- The fixed members alone rule out every challenger outside the open region. -/
def Guarded (B : Set C) : Prop :=
  ∀ c, ¬ OpenLeft B c → ∀ s t, W s t → ¬ Blocks R c B s t

/-- Start bound required of the pivot voter. -/
def StartsBy (B : Set C) (x : V) : Prop :=
  ∀ c, OpenLeft B c → ∀ s t, W s t → Blocks R c B s t → s ≤ x

def Tail (B : Set C) (v : C) : Set C :=
  {d | OpenLeft B d ∧ v ≤ d}

def Keep (P : Set C) (z : C) : Set C :=
  {d | d ∈ P ∧ d < z}

variable {R W} {i j a x s t : V} {c d u v z : C} {B P D E : Set C}

theorem pref_asymm (h : R.pref i c d) : ¬ R.pref i d c :=
  fun h' => R.irrefl i c (R.trans h h')

theorem pref_left (hij : i ≤ j) (hcd : c < d) (h : R.pref j c d) : R.pref i c d := by
  rcases R.total (i := i) hcd.ne with win | lose
  · exact win
  · exact (pref_asymm h (R.right hij hcd lose)).elim

theorem blocks_subset (h : Blocks R c D s t) (sub : E ⊆ D) : Blocks R c E s t :=
  ⟨h.1, fun l hsl hlt b hb => h.2 l hsl hlt b (sub hb)⟩

theorem stable_superset (h : Stable R W D) (sub : D ⊆ E) : Stable R W E :=
  fun b l r hw block => h b l r hw (blocks_subset block sub)

/-- A pairwise win at both ends holds throughout the interval. -/
theorem beats_between (hij : i ≤ j) (hjt : j ≤ t) (hi : Beats R i c D)
    (ht : Beats R t c D) : Beats R j c D := by
  intro b hb
  rcases lt_trichotomy c b with left | eq | right
  · exact pref_left hjt left (ht b hb)
  · subst b
    exact (R.irrefl i c (hi c hb)).elim
  · exact R.right hij right (hi b hb)

/-- A member that is not best can be removed at this voter without creating a new win. -/
theorem beats_inactive (h : ¬ Top R i v (insert v D)) (win : Beats R i c D) :
    R.pref i c v := by
  by_contra no
  apply h
  refine ⟨Set.mem_insert v D, ?_⟩
  intro b hb hne
  have hb' : b ∈ D := (Set.mem_insert_iff.mp hb).resolve_left hne
  rcases R.total (i := i) hne with bv | vb
  · exact (no (R.trans (win b hb') bv)).elim
  · exact vb

/-- At and beyond the first active voter, the auxiliary choice weakly dominates the old one. -/
theorem auxiliary_dominates (hv : OpenLeft B v) (hu : Top R a u (Tail B v))
    (hai : a ≤ i) : u = v ∨ R.pref i u v := by
  rcases eq_or_lt_of_le hu.1.2 with eq | lt
  · exact Or.inl eq.symm
  · exact Or.inr (R.right hai lt (hu.2 v ⟨hv, le_rfl⟩ lt.ne))

theorem auxiliary_stable (old : Stable R W (insert v (B ∪ P))) (hv : OpenLeft B v)
    (first : ∀ l, l < a → ¬ Top R l v (insert v (B ∪ P)))
    (hu : Top R a u (Tail B v)) : Stable R W (insert u (B ∪ P)) := by
  intro b l r hw block
  apply old b l r hw
  refine ⟨block.1, ?_⟩
  intro k hlk hkr e he
  have win := block.2 k hlk hkr
  rcases Set.mem_insert_iff.mp he with rfl | he'
  · rcases lt_or_ge k a with early | late
    · exact beats_inactive (first k early) (fun f hf => win f (Set.mem_insert_of_mem u hf))
    · have bu := win u (Set.mem_insert u _)
      rcases auxiliary_dominates hv hu late with eq | uv
      · exact eq ▸ bu
      · exact R.trans bu uv
  · exact win e (Set.mem_insert_of_mem u he')

/-- From the first active voter on, the auxiliary choice beats every residual member. -/
theorem auxiliary_beats_rest (hv : OpenLeft B v) (hp : ∀ p ∈ P, p < v)
    (active : Top R a v (insert v (B ∪ P))) (hu : Top R a u (Tail B v))
    (hai : a ≤ i) : Beats R i u P := by
  intro p hmem
  have pv := hp p hmem
  have vp := R.right hai pv (active.2 p (Set.mem_insert_of_mem v (Or.inr hmem)) pv.ne)
  rcases auxiliary_dominates hv hu hai with eq | uv
  · exact eq.symm ▸ vp
  · exact R.trans uv vp

/-- No open challenger to the right of the auxiliary choice blocks the fixed set plus it. -/
theorem protect_later (aux : Stable R W (insert u (B ∪ P))) (hv : OpenLeft B v)
    (hp : ∀ p ∈ P, p < v) (active : Top R a v (insert v (B ∪ P)))
    (hu : Top R a u (Tail B v)) (hc : OpenLeft B c) (huc : u < c) (hw : W s t) :
    ¬ Blocks R c (insert u B) s t := by
  intro block
  have uc := hu.2 c ⟨hc, le_trans hu.1.2 huc.le⟩ huc.ne'
  have late : a < s := by
    by_contra! hsa
    exact pref_asymm (pref_left hsa huc uc) (block.2 s le_rfl block.1 u (Set.mem_insert u _))
  apply aux c s t hw
  refine ⟨block.1, ?_⟩
  intro k hsk hkt b hb
  have win := block.2 k hsk hkt
  rcases Set.mem_insert_iff.mp hb with eq | hb'
  · subst b
    exact win u (Set.mem_insert u _)
  rcases hb' with fixed | rem
  · exact win b (Set.mem_insert_of_mem u fixed)
  · exact R.trans (win u (Set.mem_insert u _))
      (auxiliary_beats_rest hv hp active hu (le_trans late.le hsk) b rem)

/-- To the left of the pivot voter, the reserved candidate dominates the clamped range. -/
theorem clamp_left (hz : Top R x z (Set.Iic u)) (hix : i ≤ x) (hzd : z ≤ d)
    (hdu : d ≤ u) : z = d ∨ R.pref i z d := by
  rcases eq_or_lt_of_le hzd with eq | lt
  · exact Or.inl eq
  · exact Or.inr (pref_left hix lt (hz.2 d hdu lt.ne'))

/-- Every candidate left of the new reservation loses at and beyond the pivot voter. -/
theorem clamp_right (hz : Top R x z (Set.Iic u)) (hxi : x ≤ i) (hcz : c < z) :
    R.pref i z c :=
  R.right hxi hcz (hz.2 c (le_trans hcz.le hz.1) hcz.ne)

theorem open_insert_iff (hz : OpenLeft B z) : OpenLeft (insert z B) c ↔ c < z := by
  constructor
  · exact fun h => h z (Set.mem_insert z _)
  · intro h b hb
    rcases Set.mem_insert_iff.mp hb with rfl | hmem
    · exact h
    · exact lt_trans h (hz b hmem)

/-- The new fixed set has no open win at the pivot or later, even at a single voter. -/
theorem open_cutoff (hz : Top R x z (Set.Iic u)) (hxi : x ≤ i)
    (hc : OpenLeft (insert z B) c) : ¬ Beats R i c (insert z B) := by
  have cz := hc z (Set.mem_insert z _)
  exact fun win => pref_asymm (clamp_right hz hxi cz) (win z (Set.mem_insert z _))

/-- Shift a win over the reservation to any candidate in the clamped range. -/
theorem through_clamp (hz : Top R x z (Set.Iic u)) (hix : i ≤ x) (hzd : z ≤ d)
    (hdu : d ≤ u) (win : R.pref i c z) : R.pref i c d := by
  rcases clamp_left hz hix hzd hdu with eq | zd
  · exact eq ▸ win
  · exact R.trans win zd

/-- On a relevant window a challenger at or after the reservation must be beyond the
auxiliary choice and must also beat that choice throughout the window. -/
theorem transfer_right (hz : Top R x z (Set.Iic u)) (hsx : s ≤ x) (hzc : z ≤ c)
    (block : Blocks R c (insert z B) s t) : u < c ∧ Blocks R c (insert u B) s t := by
  have cz := block.2 s le_rfl block.1 z (Set.mem_insert z _)
  have huc : u < c := by
    by_contra! hcu
    exact R.irrefl s c (through_clamp hz hsx hzc hcu cz)
  have cu := through_clamp hz hsx hz.1 le_rfl cz
  refine ⟨huc, block.1, ?_⟩
  intro k hsk hkt b hb
  rcases Set.mem_insert_iff.mp hb with rfl | fixed
  · exact R.right hsk huc cu
  · exact block.2 k hsk hkt b (Set.mem_insert_of_mem z fixed)

/-- After fixing the reservation, every challenger outside its new open region is stopped
by the fixed candidates alone. -/
theorem reservation_guarded (guard : Guarded R W B) (start : StartsBy R W B x)
    (hu : Top R a u (Tail B v)) (hz : Top R x z (Set.Iic u))
    (later : ∀ b, OpenLeft B b → u < b → ∀ l r, W l r → ¬ Blocks R b (insert u B) l r) :
    Guarded R W (insert z B) := by
  intro b outside l r hw block
  have fixed : Blocks R b B l r := blocks_subset block (Set.subset_insert z B)
  by_cases hb : OpenLeft B b
  · have zo : OpenLeft B z := fun e he => lt_of_le_of_lt hz.1 (hu.1.1 e he)
    have zb : z ≤ b := le_of_not_gt (fun h => outside ((open_insert_iff zo).mpr h))
    obtain ⟨ub, moved⟩ := transfer_right hz (start b hb l r hw fixed) zb block
    exact later b hb ub l r hw moved
  · exact guard b hb l r hw fixed

/-- Any block from the left must end strictly before the pivot, so it survives restoration
of all discarded members and of the auxiliary choice. -/
theorem transfer_left (hp : ∀ p ∈ P, p < v) (hvu : v ≤ u)
    (hz : Top R x z (Set.Iic u)) (hcz : c < z)
    (block : Blocks R c (insert z (B ∪ Keep P z)) s t) :
    t < x ∧ Blocks R c (insert u (B ∪ P)) s t := by
  have early : t < x := by
    by_contra! hxt
    exact pref_asymm (clamp_right hz hxt hcz) (block.2 t block.1 le_rfl z (Set.mem_insert z _))
  refine ⟨early, block.1, ?_⟩
  intro k hsk hkt b hb
  have win := block.2 k hsk hkt
  have cz := win z (Set.mem_insert z _)
  have hkx := le_trans hkt early.le
  rcases Set.mem_insert_iff.mp hb with rfl | hb'
  · exact through_clamp hz hkx hz.1 le_rfl cz
  rcases hb' with fixed | rem
  · exact win b (Set.mem_insert_of_mem z (Or.inl fixed))
  rcases lt_or_ge b z with kept | dropped
  · exact win b (Set.mem_insert_of_mem z (Or.inr ⟨rem, kept⟩))
  · exact through_clamp hz hkx dropped (le_trans (hp b rem).le hvu) cz

theorem reservation_stable (guard : Guarded R W (insert z B))
    (aux : Stable R W (insert u (B ∪ P))) (hp : ∀ p ∈ P, p < v) (hvu : v ≤ u)
    (hz : Top R x z (Set.Iic u)) : Stable R W (insert z (B ∪ Keep P z)) := by
  intro b l r hw block
  by_cases hb : OpenLeft (insert z B) b
  · have bz := hb z (Set.mem_insert z _)
    exact aux b l r hw (transfer_left hp hvu hz bz block).2
  · apply guard b hb l r hw
    apply blocks_subset block
    intro e he
    rcases Set.mem_insert_iff.mp he with eq | fixed
    · subst e
      exact Set.mem_insert z _
    · exact Set.mem_insert_of_mem z (Or.inl fixed)

/-- The fixed set gains one candidate. The other selected candidates that remain are
exactly those in the residual set strictly to its left. -/
structure Reservation (R : Profile V C) (W : V → V → Prop) (B P : Set C) (x : V) (z : C) : Prop where
  available : OpenLeft B z
  guarded : Guarded R W (insert z B)
  retained : Stable R W (insert z (B ∪ Keep P z))
  direct : Stable R W (insert z (B ∪ P))
  dominates : ∀ i, x ≤ i → ∀ b, b < z → R.pref i z b

/-- The auxiliary candidate certifies the direct exchange but need never be installed. -/
theorem reserve_pivot (old : Stable R W (insert v (B ∪ P))) (guard : Guarded R W B)
    (start : StartsBy R W B x) (hv : OpenLeft B v) (hp : ∀ p ∈ P, p < v)
    (active : Top R a v (insert v (B ∪ P)))
    (first : ∀ l, l < a → ¬ Top R l v (insert v (B ∪ P)))
    (hu : Top R a u (Tail B v)) (hz : Top R x z (Set.Iic u)) : Reservation R W B P x z := by
  have aux := auxiliary_stable old hv first hu
  have stop := reservation_guarded guard start hu hz (fun _ hb h _ _ hw =>
    protect_later aux hv hp active hu hb h hw)
  have stable := reservation_stable stop aux hp hu.1.2 hz
  refine ⟨fun b hb => lt_of_le_of_lt hz.1 (hu.1.1 b hb), stop, stable, ?_, ?_⟩
  · apply stable_superset stable
    intro b hb
    rcases Set.mem_insert_iff.mp hb with eq | fixed | kept
    · exact Set.mem_insert_iff.mpr (Or.inl eq)
    · exact Set.mem_insert_of_mem z (Or.inl fixed)
    · exact Set.mem_insert_of_mem z (Or.inr kept.1)
  · exact fun _ hi _ hb => clamp_right hz hi hb

/-- Existence of a best candidate uses only finiteness, totality and transitivity. -/
theorem exists_top (R : Profile V C) (i : V) (fin : D.Finite) (hne : D.Nonempty) :
    ∃ b, Top R i b D := by
  induction D, fin using Set.Finite.induction_on with
  | empty => exact (Set.not_nonempty_empty hne).elim
  | @insert b S hbs _ ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨e, he⟩ := ih hs
      have hbe : b ≠ e := fun eq => hbs (eq.symm ▸ he.1)
      rcases R.total (i := i) hbe with be | eb
      · refine ⟨b, Set.mem_insert b S, ?_⟩
        intro f hf hfb
        have hf' := (Set.mem_insert_iff.mp hf).resolve_left hfb
        rcases eq_or_ne f e with eq | ne
        · exact eq.symm ▸ be
        · exact R.trans be (he.2 f hf' ne)
      · refine ⟨e, Set.mem_insert_of_mem b he.1, ?_⟩
        intro f hf hfe
        rcases Set.mem_insert_iff.mp hf with eq | hf'
        · exact eq.symm ▸ eb
        · exact he.2 f hf' hfe
    · refine ⟨b, Set.mem_insert b S, ?_⟩
      intro e he heb
      exact (hs ⟨e, (Set.mem_insert_iff.mp he).resolve_left heb⟩).elim

/-- With finite voters and candidates it suffices that the last member is active somewhere.
The first active voter and both best candidates are selected inside the proof. -/
theorem exists_reservation [Finite V] [Finite C] (old : Stable R W (insert v (B ∪ P)))
    (guard : Guarded R W B) (start : StartsBy R W B x) (hv : OpenLeft B v)
    (hp : ∀ p ∈ P, p < v) (active : ∃ l, Top R l v (insert v (B ∪ P))) :
    ∃ z, Reservation R W B P x z := by
  let F := {l : V // Top R l v (insert v (B ∪ P))}
  have : Nonempty F := by
    obtain ⟨l, hl⟩ := active
    exact ⟨⟨l, hl⟩⟩
  obtain ⟨f, least⟩ := Finite.exists_min (fun l : F => l.val)
  have first : ∀ l, l < f.val → ¬ Top R l v (insert v (B ∪ P)) :=
    fun l hlt top => (not_le.mpr hlt) (least ⟨l, top⟩)
  obtain ⟨u, hu⟩ := exists_top R f.val (Set.toFinite (Tail B v)) ⟨v, hv, le_rfl⟩
  obtain ⟨z, hz⟩ := exists_top R x (Set.toFinite (Set.Iic u)) ⟨u, le_rfl⟩
  exact ⟨z, reserve_pivot old guard start hv hp f.property first hu hz⟩

/-- Every kept member is open under the enlarged fixed set. -/
theorem kept_open (h : Reservation R W B P x z) (hc : c ∈ Keep P z) :
    OpenLeft (insert z B) c :=
  (open_insert_iff h.available).mpr hc.2

theorem kept_budget [Finite C] {r : ℕ} (hp : ∀ p ∈ P, p < v)
    (budget : (insert v P).ncard ≤ r) (z : C) : (Keep P z).ncard + 1 ≤ r := by
  have hnot : v ∉ P := fun hv => (lt_irrefl v) (hp v hv)
  rw [Set.ncard_insert_of_notMem hnot] at budget
  have sub : Keep P z ⊆ P := fun _ h => h.1
  exact le_trans (Nat.add_le_add_right (Set.ncard_le_ncard sub) 1) budget

/-! ## Consecutive voters

Voters are indexed by `Fin n`. Position `i` in the proof has one-based number `i.val + 1`.
An upper bound on all open wins suffices throughout, so a longest prefix need not be chosen.
-/

variable {n q r N : ℕ}

/-- Exactly q consecutive voters, inclusive of both endpoints. -/
def Window (q : ℕ) (l h : Fin n) : Prop := l.val + q = h.val + 1

def OpenBound (S : Profile (Fin n) C) (B : Set C) (N : ℕ) : Prop :=
  ∀ b, OpenLeft B b → ∀ l, Beats S l b B → l.val + 1 ≤ N

variable {S : Profile (Fin n) C} {y : Fin n}

theorem window_start (bound : OpenBound S B N) (room : N < (r + 1) * q)
    (pivot : y.val + 1 = min (r * q) N) : StartsBy S (Window q) B y := by
  intro b hb l h hw block
  have last := bound b hb h (block.2 h block.1 le_rfl)
  have order : l.val ≤ h.val := block.1
  rw [Nat.add_mul, Nat.one_mul] at room
  unfold Window at hw
  change l.val ≤ y.val
  omega

theorem pivot_exists (hq : 0 < q) (hr : 0 < r) (enough : q ≤ N) (hn : N ≤ n) :
    ∃ y : Fin n, y.val + 1 = min (r * q) N := by
  have pos : 0 < r * q := Nat.mul_pos hr hq
  refine ⟨⟨min (r * q) N - 1, by omega⟩, ?_⟩
  change min (r * q) N - 1 + 1 = min (r * q) N
  omega

theorem reservation_bound (res : Reservation S (Window q) B P y z) :
    OpenBound S (insert z B) y.val := by
  intro b hb l win
  have early : l < y := by
    by_contra! hyl
    exact pref_asymm (res.dominates l hyl b (hb z (Set.mem_insert z _)))
      (win z (Set.mem_insert z _))
  exact early

theorem terminal_stable (guard : Guarded S (Window q) B) (bound : OpenBound S B N)
    (small : N < q) : Stable S (Window q) B := by
  intro b l h hw block
  by_cases hb : OpenLeft B b
  · have last := bound b hb h (block.2 h block.1 le_rfl)
    unfold Window at hw
    omega
  · exact guard b hb l h hw block

/-- A full active descent step with the prescribed pivot and one fewer available slot.
The next prefix bound is strictly less than the pivot's one-based position. -/
theorem active_descent [Finite C] (hq : 0 < q) (hr : 0 < r) (enough : q ≤ N) (hn : N ≤ n)
    (room : N < (r + 1) * q) (guard : Guarded S (Window q) B) (bound : OpenBound S B N)
    (old : Stable S (Window q) (insert v (B ∪ P))) (hv : OpenLeft B v)
    (hp : ∀ p ∈ P, p < v) (budget : (insert v P).ncard ≤ r)
    (active : ∃ l, Top S l v (insert v (B ∪ P))) :
    ∃ (y : Fin n) (z : C), y.val + 1 = min (r * q) N ∧
      Reservation S (Window q) B P y z ∧ OpenBound S (insert z B) y.val ∧
      y.val < r * q ∧ (Keep P z).ncard ≤ r - 1 ∧
      ∀ b ∈ Keep P z, OpenLeft (insert z B) b := by
  obtain ⟨y, pivot⟩ := pivot_exists hq hr enough hn
  have start := window_start bound room pivot
  obtain ⟨z, res⟩ := exists_reservation old guard start hv hp active
  have size := kept_budget hp budget z
  exact ⟨y, z, pivot, res, reservation_bound res, by omega, by omega,
    fun _ hb => kept_open res hb⟩

/-- Removing an everywhere inactive member preserves stability on every test interval. -/
theorem remove_inactive (old : Stable R W (insert v D)) (inactive : ¬ ∃ l, Top R l v (insert v D)) :
    Stable R W D := by
  intro b l r hw block
  apply old b l r hw
  refine ⟨block.1, ?_⟩
  intro k hlk hkr f hf
  have win := block.2 k hlk hkr
  rcases Set.mem_insert_iff.mp hf with eq | rest
  · subst f
    exact beats_inactive (fun top => inactive ⟨k, top⟩) win
  · exact win f rest

/-- If the fixed set is unstable, we can prune to a nonempty residual committee whose
greatest candidate is active. Choose a smallest stable residual subset and take its maximum.
Every intermediate superset of this pruned committee is stable. -/
theorem prune_to_active [Finite C] (old : Stable R W (B ∪ D)) (needed : ¬ Stable R W B) :
    ∃ (v : C) (P : Set C), insert v P ⊆ D ∧ (∀ p ∈ P, p < v) ∧
      Stable R W (insert v (B ∪ P)) ∧ ∃ l, Top R l v (insert v (B ∪ P)) := by
  let F := {E : Set C // E ⊆ D ∧ Stable R W (B ∪ E)}
  have : Nonempty F := ⟨⟨D, Set.Subset.rfl, old⟩⟩
  obtain ⟨f, least⟩ := Finite.exists_min (fun e : F => e.val.ncard)
  have ne : f.val.Nonempty := by
    by_contra hn
    have empty := Set.not_nonempty_iff_eq_empty.mp hn
    have h := f.property.2
    rw [empty, Set.union_empty] at h
    exact needed h
  have : Nonempty ↥f.val := ne.to_subtype
  obtain ⟨b, greatest⟩ := Finite.exists_max (fun e : ↥f.val => e.val)
  let P := {p | p ∈ f.val ∧ p ≠ b.val}
  have eq : insert b.val P = f.val := by
    ext p
    constructor
    · intro hp
      rcases Set.mem_insert_iff.mp hp with same | other
      · exact same.symm ▸ b.property
      · exact other.1
    · intro hp
      rcases eq_or_ne p b.val with same | other
      · exact Set.mem_insert_iff.mpr (Or.inl same)
      · exact Set.mem_insert_of_mem b.val ⟨hp, other⟩
  have sub : insert b.val P ⊆ D := eq.symm ▸ f.property.1
  have stable : Stable R W (insert b.val (B ∪ P)) := by
    rw [← Set.union_insert, eq]
    exact f.property.2
  refine ⟨b.val, P, sub, ?_, stable, ?_⟩
  · intro p hp
    exact lt_of_le_of_ne (greatest ⟨p, hp.1⟩) hp.2
  · by_contra inactive
    have sm := remove_inactive stable inactive
    have ps : P ⊆ D := fun _ h => sub (Set.mem_insert_of_mem b.val h)
    have hmin : f.val.ncard ≤ P.ncard := least ⟨P, ps, sm⟩
    have hnot : b.val ∉ P := fun h => h.2 rfl
    rw [← eq, Set.ncard_insert_of_notMem hnot] at hmin
    exact Nat.not_succ_le_self _ hmin

/-- The invariant with an upper bound N on the open prefix lengths. -/
structure State (S : Profile (Fin n) C) (q : ℕ) (B D : Set C) (r N : ℕ) : Prop where
  avail : ∀ b ∈ D, OpenLeft B b
  size : D.ncard ≤ r
  stable : Stable S (Window q) (B ∪ D)
  guarded : Guarded S (Window q) B
  bound : OpenBound S B N
  room : N < (r + 1) * q
  within : N ≤ n

theorem initial_state (old : Stable S (Window q) D) (size : D.ncard ≤ r)
    (room : n < (r + 1) * q) : State S q ∅ D r n := by
  refine ⟨?_, size, ?_, ?_, ?_, room, le_rfl⟩
  · exact fun _ _ _ h => False.elim h
  · rwa [Set.empty_union]
  · exact fun _ no => (no (fun _ h => False.elim h)).elim
  · exact fun _ _ l _ => l.isLt

/-- The descent either terminates or yields a direct reservation and the full invariant
at budget r - 1. No activity, extremality, or chosen favourites are required as inputs. -/
theorem descent_step [Finite C] (hq : 0 < q) (st : State S q B D r N) :
    Stable S (Window q) B ∨
    ∃ (v : C) (P : Set C) (y : Fin n) (z : C),
      0 < r ∧ insert v P ⊆ D ∧ (∀ p ∈ P, p < v) ∧
      Stable S (Window q) (insert v (B ∪ P)) ∧
      y.val + 1 = min (r * q) N ∧ Reservation S (Window q) B P y z ∧
      State S q (insert z B) (Keep P z) (r - 1) y.val := by
  by_cases stop : Stable S (Window q) B
  · exact Or.inl stop
  right
  have enough : q ≤ N := le_of_not_gt (fun h => stop (terminal_stable st.guarded st.bound h))
  have hr : 0 < r := by
    by_contra! zero
    have room := st.room
    rw [Nat.eq_zero_of_le_zero zero, Nat.zero_add, Nat.one_mul] at room
    exact (not_lt.mpr enough) room
  obtain ⟨v, P, sub, hp, old, active⟩ := prune_to_active st.stable stop
  have hv := st.avail v (sub (Set.mem_insert v P))
  have size := le_trans (Set.ncard_le_ncard sub) st.size
  obtain ⟨y, z, pivot, res, bound, room, budget, avail⟩ :=
    active_descent hq hr enough st.within st.room st.guarded st.bound old hv hp size active
  refine ⟨v, P, y, z, hr, sub, hp, old, pivot, res, avail, budget, ?_,
    res.guarded, bound, ?_, y.isLt.le⟩
  · rw [Set.insert_union]
    exact res.retained
  · rw [Nat.sub_add_cancel hr]
    exact room

/-! ## Realizing the descent by single moves -/

/-- A route of stable sets. Its last index counts exchanges, with deletions free.
Each exchange removes a member and introduces a genuinely new candidate. -/
inductive Route (R : Profile V C) (W : V → V → Prop) : Set C → Set C → ℕ → Prop where
  | stay {D : Set C} : Stable R W D → Route R W D D 0
  | drop {D : Set C} {b : C} : b ∉ D → Stable R W (insert b D) → Stable R W D →
      Route R W (insert b D) D 0
  | swap {D : Set C} {b e : C} : b ∉ D → e ∉ insert b D → Stable R W (insert b D) →
      Stable R W (insert e D) → Route R W (insert b D) (insert e D) 1
  | join {D E F : Set C} {l h : ℕ} : Route R W D E l → Route R W E F h → Route R W D F (l + h)

theorem route_size [Finite C] {m : ℕ} (path : Route R W D E m) : E.ncard ≤ D.ncard := by
  induction path with
  | stay => exact le_rfl
  | drop => exact Set.ncard_le_ncard_insert _ _
  | @swap F b e hb he _ _ =>
    have fresh : e ∉ F := fun h => he (Set.mem_insert_of_mem b h)
    rw [Set.ncard_insert_of_notMem fresh, Set.ncard_insert_of_notMem hb]
  | join _ _ left right => exact le_trans right left

theorem delete_extras (stable : Stable R W D) (fin : E.Finite) : Route R W (D ∪ E) D 0 := by
  induction E, fin using Set.Finite.induction_on with
  | empty =>
    rw [Set.union_empty]
    exact .stay stable
  | @insert e F _ _ ih =>
    rw [Set.union_insert]
    by_cases present : e ∈ D ∪ F
    · rw [Set.insert_eq_of_mem present]
      exact ih
    · have h := stable_superset stable (Set.subset_union_left (t := F))
      have old := stable_superset h (Set.subset_insert e _)
      exact Route.join (.drop present old h) ih

theorem delete_to_subset [Finite C] (stable : Stable R W D) (sub : D ⊆ E) :
    Route R W E D 0 := by
  have path := delete_extras stable (Set.toFinite E)
  rwa [Set.union_eq_self_of_subset_left sub] at path

/-- If the reservation is already present only deletions are needed. Otherwise the
old greatest member is exchanged directly for it before any remaining deletions. -/
theorem reservation_route [Finite C] (old : Stable R W (insert v (B ∪ P)))
    (hv : OpenLeft B v) (hp : ∀ p ∈ P, p < v) (res : Reservation R W B P x z) :
    ∃ m, m ≤ 1 ∧ Route R W (insert v (B ∪ P)) (insert z B ∪ Keep P z) m := by
  rw [Set.insert_union]
  have sub : B ∪ Keep P z ⊆ B ∪ P := by
    rintro b (fixed | kept)
    · exact Or.inl fixed
    · exact Or.inr kept.1
  by_cases present : z ∈ insert v (B ∪ P)
  · refine ⟨0, Nat.zero_le _, delete_to_subset res.retained ?_⟩
    exact Set.insert_subset present (Set.Subset.trans sub (Set.subset_insert v _))
  · have hnot : v ∉ B ∪ P := by
      rintro (fixed | rem)
      · exact (lt_irrefl v) (hv v fixed)
      · exact (lt_irrefl v) (hp v rem)
    have swap := Route.swap hnot present old res.direct
    have rest := delete_to_subset res.retained (Set.insert_subset_insert (a := z) sub)
    exact ⟨1, le_rfl, Route.join swap rest⟩

/-- The slots r, r - 1, ..., d + 1 are occupied in that order. Each new candidate
precedes all previously fixed ones and wins against every earlier candidate by voter r*q.
The witnessing voter is retained even when r*q is beyond the electorate. -/
inductive Reservations (S : Profile (Fin n) C) (q : ℕ) : Set C → ℕ → Set C → ℕ → Prop where
  | stop {B : Set C} {r : ℕ} : Reservations S q B r B r
  | reserve {B F : Set C} {r d : ℕ} {z : C} {y : Fin n} :
      0 < r → OpenLeft B z → y.val + 1 ≤ r * q →
      (∀ l, y ≤ l → ∀ b, b < z → S.pref l z b) →
      Reservations S q (insert z B) (r - 1) F d → Reservations S q B r F d

theorem reservation_count [Finite C] {F : Set C} {d : ℕ}
    (slots : Reservations S q B r F d) : F.ncard + d = B.ncard + r := by
  induction slots with
  | stop => rfl
  | @reserve B F r d z y hr avail _ _ _ ih =>
    have fresh : z ∉ B := fun h => (lt_irrefl z) (avail z h)
    rw [Set.ncard_insert_of_notMem fresh] at ih
    omega

/-- Repeated descent reaches a stable fixed set without removing any earlier reservation.
The number of exchanges is at most the number of occupied new slots. -/
theorem finish_descent [Finite C] (hq : 0 < q) (st : State S q B D r N) :
    ∃ (F : Set C) (m d : ℕ), B ⊆ F ∧ Stable S (Window q) F ∧ m + d ≤ r ∧
      Reservations S q B r F d ∧ Route S (Window q) (B ∪ D) F m := by
  induction r using Nat.strong_induction_on generalizing B D N with
  | h r ih =>
    rcases descent_step hq st with terminal | ⟨v, P, y, z, hr, sub, hp, old, pivot, res, next⟩
    · exact ⟨B, 0, r, Set.Subset.rfl, terminal, by omega, .stop,
        delete_to_subset terminal Set.subset_union_left⟩
    have prune : Route S (Window q) (B ∪ D) (insert v (B ∪ P)) 0 := by
      apply delete_to_subset old
      rw [← Set.union_insert]
      exact Set.union_subset_union Set.Subset.rfl sub
    have hv := st.avail v (sub (Set.mem_insert v P))
    obtain ⟨l, one, move⟩ := reservation_route old hv hp res
    obtain ⟨F, m, d, fixed, stable, bound, slots, tail⟩ := ih (r - 1) (by omega) next
    have within : y.val + 1 ≤ r * q := by omega
    exact ⟨F, 0 + l + m, d, Set.Subset.trans (Set.subset_insert z B) fixed,
      stable, by omega, .reserve hr res.available within res.dominates slots,
      Route.join (Route.join prune move) tail⟩

/-- From a stable committee of size at most k to the stable reserved set. The last d
unused slots in the descent are the first d empty positions for installation. -/
theorem reserve_committee [Finite C] {k : ℕ} (hq : 0 < q) (capacity : n / q ≤ k)
    (size : D.ncard ≤ k) (old : Stable S (Window q) D) :
    ∃ (F : Set C) (m d : ℕ), Stable S (Window q) F ∧ F.ncard + d = k ∧ m ≤ F.ncard ∧
      Reservations S q ∅ k F d ∧ Route S (Window q) D F m := by
  have room : n < (k + 1) * q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_of_le capacity)
  obtain ⟨F, m, d, _, stable, bound, slots, path⟩ :=
    finish_descent hq (initial_state old size room)
  have count := reservation_count slots
  rw [Set.ncard_empty, Nat.zero_add] at count
  rw [Set.empty_union] at path
  exact ⟨F, m, d, stable, count, by omega, slots, path⟩

end SingleCrossing
