import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Lattice.Lemmas

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section
namespace RootGame
open Finset

variable {V : Type*} {g : V → V → Prop} {A S T : Finset V} {a b x y : V}

/-- Every property propagated along internal edges from one vertex reaches the whole set. -/
def Joined (g : V → V → Prop) (S : Finset V) : Prop :=
  ∀ p : V → Prop, (∀ i ∈ S, ∀ j ∈ S, g i j → p i → p j) →
    ∀ i ∈ S, p i → ∀ j ∈ S, p j

theorem cross (h : Joined g S) (p : V → Prop) (ha : a ∈ S) (hb : b ∈ S)
    (hp : p a) (hn : ¬p b) : ∃ i ∈ S, ∃ j ∈ S, g i j ∧ p i ∧ ¬p j := by
  by_contra hno
  refine hn (h p ?_ a ha hp b hb)
  intro i hi j hj e pi
  by_contra nj
  exact hno ⟨i, hi, j, hj, e, pi, nj⟩

theorem singleton_joined (g : V → V → Prop) (x : V) : Joined g {x} := by
  intro p _ i hi h j hj
  rw [mem_singleton.mp hi] at h
  rwa [mem_singleton.mp hj]

variable [DecidableEq V]

theorem combine (hS : Joined g S) (hT : Joined g T) (ha : a ∈ S) (hb : b ∈ T)
    (e : g a b) (f : g b a) : Joined g (S ∪ T) := by
  intro p step i hi pi j hj
  have l : ∀ s ∈ S, p s → ∀ t ∈ S, p t := by
    apply hS p
    exact fun s hs t ht ↦ step s (mem_union_left T hs) t (mem_union_left T ht)
  have r : ∀ s ∈ T, p s → ∀ t ∈ T, p t := by
    apply hT p
    exact fun s hs t ht ↦ step s (mem_union_right S hs) t (mem_union_right S ht)
  have pa : p a := by
    rcases mem_union.mp hi with H | H
    · exact l _ H pi _ ha
    · exact step _ (mem_union_right S hb) _ (mem_union_left T ha) f (r _ H pi _ hb)
  rcases mem_union.mp hj with H | H
  · exact l _ ha pa _ H
  · exact r _ hb (step _ (mem_union_left T ha) _ (mem_union_right S hb) e pa) _ H

theorem add_point (h : Joined g S) (ha : a ∈ S) (e : g a b) (f : g b a) :
    Joined g (insert b S) := by
  rw [← singleton_union]
  exact combine (singleton_joined g b) h (mem_singleton_self _) ha f e

/-- In the ambient bundle, edges leaving a piece can land only at its anchor. -/
def Anchored (g : V → V → Prop) (A : Finset V) (y : V) (S : Finset V) : Prop :=
  ∀ i ∈ S, ∀ j ∈ A, g i j → j ∈ S ∨ j = y

omit [DecidableEq V] in
theorem stay (hc : Joined g T) (ha : T ⊆ A) (hs : Anchored g A y S)
    (hy : y ∉ T) (hx : x ∈ S) (ht : x ∈ T) : T ⊆ S := by
  refine fun j hj ↦ hc (· ∈ S) ?_ x ht hx j hj
  intro i _ k hk e hi
  exact (hs i hi k (ha hk) e).resolve_right (fun q ↦ hy (q ▸ hk))

theorem anchor_remainder (sym : ∀ ⦃i j⦄, g i j → g j i) (h : Joined g A)
    (hs : Anchored g A y S) : Joined g (A \ S) := by
  intro p step i hi hp j hj
  have hs₁ := mem_sdiff.mp hi
  have hs₂ := mem_sdiff.mp hj
  have claim : ∀ u ∈ A, (u ∈ S → p y) ∧ (u ∉ S → p u) := by
    refine h (fun u ↦ (u ∈ S → p y) ∧ (u ∉ S → p u)) ?_ i hs₁.1
      ⟨fun he ↦ (hs₁.2 he).elim, fun _ ↦ hp⟩
    intro u hu v hv e hq
    by_cases us : u ∈ S
    · refine ⟨fun _ ↦ hq.1 us, fun vn ↦ ?_⟩
      rw [(hs u us v hv e).resolve_left vn]
      exact hq.1 us
    · by_cases vs : v ∈ S
      · refine ⟨fun _ ↦ ?_, fun vn ↦ (vn vs).elim⟩
        have eq := (hs v vs u hu (sym e)).resolve_left us
        exact eq ▸ hq.2 us
      · exact ⟨fun q ↦ (vs q).elim,
          fun _ ↦ step _ (mem_sdiff.mpr ⟨hu, us⟩) _ (mem_sdiff.mpr ⟨hv, vs⟩) e (hq.2 us)⟩
  exact (claim j hs₂.1).2 hs₂.2

/-- A largest connected extension of the seed that omits the anchor. -/
theorem extend_piece (sym : ∀ ⦃i j⦄, g i j → g j i) (h : Joined g T)
    (ha : T ⊆ A) (hy : y ∉ T) :
    ∃ S ⊆ A, T ⊆ S ∧ y ∉ S ∧ Joined g S ∧ Anchored g A y S := by
  classical
  let s := A.powerset.filter (fun U ↦ T ⊆ U ∧ y ∉ U ∧ Joined g U)
  have ht : T ∈ s := mem_filter.mpr ⟨mem_powerset.mpr ha, Subset.rfl, hy, h⟩
  obtain ⟨S, hm, hmax⟩ := exists_max_image s card ⟨T, ht⟩
  obtain ⟨hsub, hts, hn, hj⟩ := mem_filter.mp hm
  have sa := mem_powerset.mp hsub
  refine ⟨S, sa, hts, hn, hj, ?_⟩
  intro i hi j hh e
  by_cases nj : j ∈ S
  · exact Or.inl nj
  right
  by_contra ne
  have hit : insert j S ∈ s := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hh sa),
      hts.trans (subset_insert _ _), ?_, add_point hj hi e (sym e)⟩
    exact fun q ↦ (mem_insert.mp q).elim (Ne.symm ne) hn
  have hc := hmax _ hit
  rw [card_insert_of_notMem nj] at hc
  exact Nat.not_succ_le_self _ hc

end RootGame
end

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section
namespace RootGame
open Finset

variable {V : Type*} [DecidableEq V] {g : V → V → Prop} {A C R T K : Finset V} {x y a : V}

/-- A transfer takes a nonempty piece of the remaining side attached to the side
already built. What remains after the transfer must still connect to the anchor. -/
def Transfer (g : V → V → Prop) (y : V) (R T K : Finset V) : Prop :=
  K ⊆ T ∧ Joined g (insert y (T \ K)) ∧
  ∃ r ∈ insert y R, ∃ a ∈ K, g r a

theorem min_transfer (hT : Joined g (insert y T)) (hy : y ∉ T) (hn : T.Nonempty) :
    ∃ K, Transfer g y R T K ∧ ∀ J, Transfer g y R T J → K.card ≤ J.card := by
  classical
  have t : Transfer g y R T T := by
    refine ⟨Subset.rfl, ?_, ?_⟩
    · rw [Finset.sdiff_self, Finset.insert_empty]
      exact singleton_joined _ _
    · obtain ⟨a, ha⟩ := hn
      obtain ⟨i, _, j, hj, e, eq, ne⟩ := cross hT (· = y) (mem_insert_self _ _)
        (mem_insert_of_mem ha) rfl (fun q ↦ hy (q ▸ ha))
      exact ⟨y, mem_insert_self _ _, j, (mem_insert.mp hj).resolve_left ne, eq ▸ e⟩
  let F := T.powerset.filter (Transfer g y R T)
  have ht : T ∈ F := mem_filter.mpr ⟨mem_powerset.mpr t.1, t⟩
  obtain ⟨K, hk, hm⟩ := exists_min_image F card ⟨T, ht⟩
  exact ⟨K, (mem_filter.mp hk).2, fun J h ↦ hm J (mem_filter.mpr ⟨mem_powerset.mpr h.1, h⟩)⟩

/-- A minimum transfer meets the remaining side only at its specified entry.
Otherwise the extra vertex could be returned without losing that entry. -/
theorem transfer_bound (sym : ∀ ⦃i j⦄, g i j → g j i)
    (h : Transfer g y R T K) (hm : ∀ J, Transfer g y R T J → K.card ≤ J.card)
    (ha : a ∈ K) (he : ∃ r ∈ insert y R, g r a) :
    Anchored g (insert y T) a (insert y (T \ K)) := by
  intro i hi j hj e
  by_cases here : j ∈ insert y (T \ K)
  · exact Or.inl here
  right
  by_contra ne
  obtain ⟨r, hr, er⟩ := he
  have jt := (mem_insert.mp hj).resolve_left (fun q ↦ here (mem_insert.mpr (.inl q)))
  have jk : j ∈ K := by
    by_contra hno
    exact here (mem_insert_of_mem (mem_sdiff.mpr ⟨jt, hno⟩))
  have hh : T \ K.erase j = insert j (T \ K) := by
    ext u
    by_cases eq : u = j
    · subst u
      simp [jt]
    · simp [eq]
  have drop : Transfer g y R T (K.erase j) := by
    refine ⟨(erase_subset _ _).trans h.1, ?_,
      r, hr, a, mem_erase.mpr ⟨Ne.symm ne, ha⟩, er⟩
    rw [hh, insert_comm]
    exact add_point h.2.1 hi e (sym e)
  exact (not_le.mpr (card_erase_lt_of_mem jk)) (hm _ drop)

theorem transfer_ready (sym : ∀ ⦃i j⦄, g i j → g j i) (hT : Joined g (insert y T))
    (hy : y ∉ T) (h : Transfer g y R T K)
    (hm : ∀ J, Transfer g y R T J → K.card ≤ J.card)
    (ha : a ∈ K) (he : ∃ r ∈ insert y R, g r a) :
    Joined g K ∧ (∀ i ∈ K, ∀ r ∈ insert y R, g r i → i = a) := by
  have hb := transfer_bound sym h hm ha he
  have rest := anchor_remainder sym hT hb
  have e : insert y T \ insert y (T \ K) = K := by
    ext u
    by_cases eq : u = y
    · subst u
      simp [show y ∉ K from fun q ↦ hy (h.1 q)]
    · have im : u ∈ K → u ∈ T := fun q ↦ h.1 q
      simp only [mem_sdiff, mem_insert, eq, false_or]
      exact ⟨fun q ↦ by by_contra no; exact q.2 ⟨q.1,no⟩, fun q ↦ ⟨im q, fun p ↦ p.2 q⟩⟩
  rw [e] at rest
  refine ⟨rest, ?_⟩
  intro i hi r hr hri
  obtain ⟨s, hs, t, ht, est, ns, nt⟩ := cross hT (· ∉ K)
    (mem_insert_self _ _) (mem_insert_of_mem (h.1 ha))
    (fun q ↦ hy (h.1 q)) (fun q ↦ q ha)
  have tk := not_not.mp nt
  have sr : s ∈ insert y (T \ K) := by
    rcases mem_insert.mp hs with q | q
    · exact mem_insert.mpr (.inl q)
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨q,ns⟩)
  have no : t ∉ insert y (T \ K) := by
    intro h'
    rcases mem_insert.mp h' with q | q
    · exact hy (q ▸ h.1 tk)
    · exact (mem_sdiff.mp q).2 tk
  have hi' := transfer_bound sym h hm hi ⟨r, hr, hri⟩
  exact ((hi' s sr t ht est).resolve_left no).symm.trans ((hb s sr t ht est).resolve_left no)

end RootGame
end

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section
namespace RootGame
open Finset

variable {V : Type*} [DecidableEq V] {g : V → V → Prop} {A C R T K : Finset V} {x y a : V}

/-- The part behind the entry has no other boundary anywhere in the bundle. -/
theorem transfer_closed (sym : ∀ ⦃i j⦄, g i j → g j i)
    (bound : Anchored g A y C) (hT : Joined g (insert y (C \ R)))
    (hy : y ∉ C) (h : Transfer g y R (C \ R) K)
    (hm : ∀ J, Transfer g y R (C \ R) J → K.card ≤ J.card)
    (ha : a ∈ K) (he : ∃ r ∈ insert y R, g r a) :
    Joined g K ∧ Anchored g A a (K.erase a) := by
  have nr : y ∉ C \ R := fun hh ↦ hy (mem_sdiff.mp hh).1
  obtain ⟨hk, left⟩ := transfer_ready sym hT nr h hm ha he
  have right := transfer_bound sym h hm ha he
  refine ⟨hk, ?_⟩
  intro i hi j hj e
  obtain ⟨ne, ik⟩ := mem_erase.mp hi
  have ic := mem_sdiff.mp (h.1 ik)
  have no : j ∉ insert y R := fun qr ↦ ne (left _ ik _ qr (sym e))
  have jc := (bound i ic.1 j hj e).resolve_right (fun q ↦ no (mem_insert.mpr (.inl q)))
  have jt : j ∈ C \ R := mem_sdiff.mpr ⟨jc, fun q ↦ no (mem_insert_of_mem q)⟩
  by_cases jk : j ∈ K
  · by_cases eq : j = a
    · exact Or.inr eq
    · exact Or.inl (mem_erase.mpr ⟨eq, jk⟩)
  have bad := right _ (mem_insert_of_mem (mem_sdiff.mpr ⟨jt, jk⟩))
    _ (mem_insert_of_mem (h.1 ik)) (sym e)
  rcases bad with f | f
  · rcases mem_insert.mp f with q | q
    · exact (hy (q ▸ ic.1)).elim
    · exact ((mem_sdiff.mp q).2 ik).elim
  · exact (ne f).elim

def Splittable (g : V → V → Prop) (y : V) (C R : Finset V) : Prop :=
  R ⊆ C ∧ Joined g (insert y R) ∧ Joined g (insert y (C \ R))

theorem transfer_grows (sym : ∀ ⦃i j⦄, g i j → g j i)
    (hr : Splittable g y C R) (hk : Joined g K) (h : Transfer g y R (C \ R) K) :
    Splittable g y C (R ∪ K) ∧ R ⊂ R ∪ K ∧ Disjoint R K := by
  obtain ⟨ks, ht, r, ra, a, ak, e⟩ := h
  have ksub : K ⊆ C := fun i hi ↦ (mem_sdiff.mp (ks hi)).1
  have dis : Disjoint R K := disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_sdiff.mp (ks h₂)).2 h₁
  refine ⟨⟨union_subset hr.1 ksub, ?_, ?_⟩, ⟨subset_union_left, ?_⟩, dis⟩
  · rw [← insert_union]
    exact combine hr.2.1 hk ra ak e (sym e)
  · have eq : C \ (R ∪ K) = (C \ R) \ K := by
      ext i
      simp only [mem_sdiff, mem_union, not_or, and_assoc]
    rw [eq]
    exact ht
  · exact fun q ↦ (mem_sdiff.mp (ks ak)).2 (q (mem_union_right R ak))

/-- An additive nonnegative vertex weight. -/
def mass (w : V → ℝ) (A : Finset V) := ∑ i ∈ A, w i

omit [DecidableEq V] in
theorem mono_mass {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (sub : R ⊆ T) :
    mass w R ≤ mass w T :=
  sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ hw _)

theorem split_mass (w : V → ℝ) (sub : R ⊆ C) :
    mass w (C \ R) + mass w R = mass w C :=
  sum_sdiff sub

theorem grow_mass (w : V → ℝ) (hd : Disjoint R K) :
    mass w (R ∪ K) = mass w R + mass w K :=
  sum_union hd

end RootGame
end

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

noncomputable section
namespace RootGame
open Finset

variable {V : Type*} [DecidableEq V] {g : V → V → Prop}
  {w : V → ℝ} {A C R T K : Finset V} {x y a : V}

def Light (g : V → V → Prop) (w : V → ℝ) (y : V) (C R : Finset V) : Prop :=
  Splittable g y C R ∧ mass w R < 4 / 25

theorem maximal_light (w : V → ℝ) (hc : Joined g (insert y C)) :
    ∃ R, Light g w y C R ∧ ∀ U, Light g w y C U → U.card ≤ R.card := by
  classical
  let F := C.powerset.filter (Light g w y C)
  have start : Light g w y C ∅ := by
    refine ⟨⟨empty_subset _, ?_, ?_⟩, ?_⟩
    · exact singleton_joined _ _
    · simpa using hc
    · norm_num [mass]
  have he : ∅ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr start.1.1, start⟩
  obtain ⟨R, hm, hm'⟩ := exists_max_image F card ⟨∅, he⟩
  exact ⟨R, (mem_filter.mp hm).2, fun U h ↦ hm' U
    (mem_filter.mpr ⟨mem_powerset.mpr h.1.1, h⟩)⟩

/-- No detachable piece of mass 0.65 forces two connected sides meeting at the anchor. -/
theorem balance (sym : ∀ ⦃i j⦄, g i j → g j i)
    (bound : Anchored g A y C) (hy : y ∉ C) (hc : Joined g (insert y C))
    (big : 97 / 100 < mass w C)
    (small : ∀ K ⊆ C, ∀ a ∈ K, Anchored g A a (K.erase a) → mass w K < 13 / 20) :
    ∃ R, Splittable g y C R ∧ 4 / 25 ≤ mass w R ∧ mass w R ≤ 81 / 100 ∧
      4 / 25 ≤ mass w (C \ R) := by
  obtain ⟨R, ⟨hr, light⟩, hm⟩ := maximal_light w hc
  have nr : y ∉ C \ R := fun hh ↦ hy (mem_sdiff.mp hh).1
  have non : (C \ R).Nonempty := by
    apply nonempty_of_ne_empty
    intro he
    have hgap := split_mass w hr.1
    rw [he, show mass w ∅ = 0 by simp [mass]] at hgap
    linarith
  obtain ⟨K, hk, hmin⟩ := min_transfer (R := R) hr.2.2 nr non
  obtain ⟨r, rr, a, ak, er⟩ := hk.2.2
  obtain ⟨kj, ka⟩ := transfer_closed sym bound hr.2.2 hy hk hmin ak ⟨r, rr, er⟩
  obtain ⟨hrk, lt, dis⟩ := transfer_grows sym hr kj hk
  have kg := small K (fun _ hi ↦ (mem_sdiff.mp (hk.1 hi)).1) a ak ka
  have newlt : mass w (R ∪ K) < 81 / 100 := by
    rw [grow_mass w dis]
    linarith
  have newge : 4 / 25 ≤ mass w (R ∪ K) := by
    by_contra! neg
    exact (not_le.mpr (card_lt_card lt)) (hm _ ⟨hrk, neg⟩)
  exact ⟨R ∪ K, hrk, newge, newlt.le, by linarith [split_mass w hrk.1]⟩

/-- A heavy off-root component and an exit vertex witnessing its attachment. -/
def Heavy (g : V → V → Prop) (w : V → ℝ) (A : Finset V) (x y : V) (C : Finset V) : Prop :=
  y ∈ A ∧ C ⊆ A ∧ x ∉ C ∧ y ∉ C ∧ Joined g C ∧ Anchored g A y C ∧ 97 / 100 < mass w C

omit [DecidableEq V] in
theorem get_heavy (sym : ∀ ⦃i j⦄, g i j → g j i) (hw : ∀ i, 0 ≤ w i)
    (hx : x ∈ A) (ht : T ⊆ A) (hn : x ∉ T) (hj : Joined g T)
    (big : 97 / 100 < mass w T) : ∃ C, Heavy g w A x x C := by
  classical
  obtain ⟨C, ca, tc, nn, join, anch⟩ := extend_piece sym hj ht hn
  exact ⟨C, hx, ca, nn, nn, join, anch, big.trans_le (mono_mass hw tc)⟩

omit [DecidableEq V] in
theorem min_heavy (first : ∃ y C, Heavy g w A x y C) :
    ∃ y C, Heavy g w A x y C ∧
      ∀ b U, Heavy g w A x b U → C.card ≤ U.card := by
  classical
  let F := A.powerset.filter (fun C ↦ ∃ y, Heavy g w A x y C)
  obtain ⟨u, H, h⟩ := first
  have he : H ∈ F := mem_filter.mpr ⟨mem_powerset.mpr h.2.1, u, h⟩
  obtain ⟨C, hC, minC⟩ := exists_min_image F card ⟨H, he⟩
  obtain ⟨y, hp⟩ := (mem_filter.mp hC).2
  exact ⟨y, C, hp, fun b U hU ↦ minC U
    (mem_filter.mpr ⟨mem_powerset.mpr hU.2.1, b, hU⟩)⟩

end RootGame
end

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

noncomputable section
namespace RootGame
open Finset

variable {V : Type*} {g : V → V → Prop} {w : V → ℝ}
  {A C R T K : Finset V} {x y a : V}

/-- Deleting the marked vertex bounds every component, and bounds the side of
the root more strongly. -/
def Gate (g : V → V → Prop) (w : V → ℝ) (A : Finset V) (x a : V) : Prop :=
  a ∈ A ∧ ∀ S ⊆ A, Joined g S → a ∉ S →
    mass w S ≤ 97 / 100 ∧ (x ∈ S → mass w S + 13 / 20 ≤ mass w A)

variable [DecidableEq V]

theorem gate_at_entry (sym : ∀ ⦃i j⦄, g i j → g j i) (hw : ∀ i, 0 ≤ w i)
    (cap : mass w A ≤ 503 / 500) (hC : Heavy g w A x y C)
    (minC : ∀ b U, Heavy g w A x b U → C.card ≤ U.card)
    (kc : K ⊆ C) (ak : a ∈ K) (anc : Anchored g A a (K.erase a))
    (large : 13 / 20 ≤ mass w K) : Gate g w A x a := by
  obtain ⟨_, ca, nx, _, _, _, _⟩ := hC
  have ka := kc.trans ca
  refine ⟨ka ak, ?_⟩
  intro S sa sj na
  by_cases outside : S ⊆ A \ K
  · have le := mono_mass hw outside
    have add := split_mass w ka
    exact ⟨by linarith, fun _ ↦ by linarith⟩
  have missed : ∃ i ∈ S, i ∉ A \ K := by
    by_contra no
    apply outside
    intro i hi
    by_contra n
    exact no ⟨i, hi, n⟩
  obtain ⟨i, hi, n⟩ := missed
  have ik : i ∈ K := by
    by_contra nk
    exact n (mem_sdiff.mpr ⟨sa hi, nk⟩)
  have ie : i ∈ K.erase a := mem_erase.mpr ⟨fun q ↦ na (q ▸ hi), ik⟩
  obtain ⟨U, ua, su, au, uj, ub⟩ := extend_piece sym sj sa na
  have sub := stay uj ua anc au ie (su hi)
  have uc : U ⊆ C := sub.trans ((erase_subset _ _).trans kc)
  have ux : x ∉ U := fun h ↦ nx (uc h)
  refine ⟨?_, fun h ↦ (ux (su h)).elim⟩
  by_contra! big
  have small : U ⊂ C := ⟨uc, fun cc ↦ au (cc (kc ak))⟩
  have heavy : Heavy g w A x a U :=
    ⟨ka ak, ua, ux, au, uj, ub, big.trans_le (mono_mass hw su)⟩
  exact (not_le.mpr (card_lt_card small)) (minC _ _ heavy)

theorem joined_anchor (sym : ∀ ⦃i j⦄, g i j → g j i) (ha : Joined g A)
    (hC : Heavy g w A x y C) : Joined g (insert y C) := by
  obtain ⟨ya, ca, _, ny, cj, bound, big⟩ := hC
  have ne : C.Nonempty := by
    apply nonempty_of_ne_empty
    intro eq
    rw [eq, show mass w ∅ = 0 by simp [mass]] at big
    norm_num at big
  obtain ⟨a, ac⟩ := ne
  obtain ⟨i, _, j, ja, e, ic, nj⟩ := cross ha (· ∈ C) (ca ac) ya ac ny
  rw [(bound i ic j ja e).resolve_left nj] at e
  exact add_point cj ic e (sym e)

/-- The complement of the off-root component can be used for both connections. -/
def Fork (g : V → V → Prop) (w : V → ℝ) (A : Finset V) (x y : V)
    (C R : Finset V) : Prop :=
  Heavy g w A x y C ∧ Joined g (A \ C) ∧ Splittable g y C R ∧
  4 / 25 ≤ mass w R ∧ mass w R ≤ 81 / 100 ∧ 4 / 25 ≤ mass w (C \ R)

theorem gate_or_fork (sym : ∀ ⦃i j⦄, g i j → g j i) (hw : ∀ i, 0 ≤ w i)
    (hx : x ∈ A) (ha : Joined g A) (cap : mass w A ≤ 503 / 500) :
    (∃ a, Gate g w A x a) ∨ ∃ y C R, Fork g w A x y C R := by
  by_cases yes : ∃ a, Gate g w A x a
  · exact Or.inl yes
  have first : ∃ y C, Heavy g w A x y C := by
    by_contra no
    refine yes ⟨x, hx, ?_⟩
    intro T ta tj nx
    refine ⟨?_, fun h ↦ (nx h).elim⟩
    by_contra! big
    exact no ⟨x, get_heavy sym hw hx ta nx tj big⟩
  obtain ⟨y, C, hc, hmin⟩ := min_heavy first
  obtain ⟨_, _, _, ny, _, bd, big⟩ := (show Heavy g w A x y C from hc)
  have sm : ∀ K ⊆ C, ∀ a ∈ K, Anchored g A a (K.erase a) → mass w K < 13 / 20 := by
    intro K kc a ak anc
    by_contra! ge
    exact yes ⟨a, gate_at_entry sym hw cap hc hmin kc ak anc ge⟩
  obtain ⟨R, l⟩ := balance sym bd ny (joined_anchor sym ha hc) big sm
  exact Or.inr ⟨y, C, R, hc, anchor_remainder sym ha bd, l⟩

end RootGame
end
