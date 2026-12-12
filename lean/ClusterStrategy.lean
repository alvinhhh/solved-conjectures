import CommitteeSwitch
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Interfaces for strategies on an arbitrary fixed set of feasible sites. -/

noncomputable section
namespace MovingCenters

variable {X : Type*}

/-- The two populations differ by the insertion or deletion of one identity. -/
def Change [DecidableEq X] (N N' : Finset X) : Prop :=
  (∃ x, x ∉ N ∧ N' = insert x N) ∨ (∃ x, x ∉ N' ∧ N = insert x N')

def Legal (M : Set X) (k : ℕ) (C : Finset X) : Prop :=
  C.card = k ∧ ∀ x ∈ C, x ∈ M

/-- Testing every finite subfamily also tests each individual site of an infinite set. -/
def GlobalCover (D : Dist X) (M : Set X) (N C : Finset X) (q : ℕ) (b : ℝ) : Prop :=
  ∀ T : Finset X, (∀ x ∈ T, x ∈ M) → Covers D T N C q b

def liveQuota (n k : ℕ) : ℕ := max 1 (quota n k)

/-- A fixed quota primitive, valid at every population of size at most kq. -/
structure FixedRule [DecidableEq X] (D : Dist X) (M : Set X) (k : ℕ) where
  live : ℕ → Finset X → Finset X → Prop
  start : ∀ q : ℕ, 0 < q → ∀ N : Finset X, N.card ≤ k * q → ∃ C, live q N C
  valid : ∀ {q N C}, live q N C → Legal M k C ∧ GlobalCover D M N C q 21
  move : ∀ {q N C N'}, live q N C → Change N N' → N'.card ≤ k * q →
    ∃ C', live q N' C' ∧ Cost C C' ≤ 1

/-- State for the omitted leaders. The two costs permit one arrival and one departure
in the retained population, to be implemented in the opposite order. -/
structure OmissionRule [DecidableEq X] (D : Dist X) (k : ℕ) where
  live : ℕ → ℕ → Finset X → Finset X → Prop
  start : ∀ N, ∃ q O, live 0 q N O
  valid : ∀ {t q N O}, live t q N O →
    0 < q ∧ (N \ O).card ≤ k * q ∧ q ≤ liveQuota N.card k ∧
    (O.Nonempty → q < liveQuota N.card k) ∧
    ∀ x ∈ O, ∀ z ∈ O, x ≠ z → ∃ w ∈ ({x,z} : Finset X),
      ∃ F : Finset X, F ⊆ N \ O ∧ q ≤ F.card ∧ ∀ i ∈ F, D.d w i ≤ D.d x z
  move : ∀ {t q N O N'}, live t q N O → t < 2 * period k → Change N N' →
    ∃ O', live (t+1) q N' O' ∧ Cost (N \ O) (N' \ O') ≤ 1 ∧ Cost (N' \ O') (N \ O) ≤ 1

/-- A plan remains available for twice the length of a transition. -/
structure ShortRule [DecidableEq X] (D : Dist X) (M : Set X) (k : ℕ) where
  live : ℕ → Finset X → Finset X → Prop
  start : ∀ N, ∃ C, live 0 N C
  valid : ∀ {t N C}, live t N C → Legal M k C ∧
    GlobalCover D M N C (liveQuota N.card k) 63
  move : ∀ {t N C N'}, live t N C → t < 2 * period k → Change N N' →
    ∃ C', live (t+1) N' C' ∧ Cost C C' ≤ 2

/-- A closed set of winning positions. The successor may be selected from the
current position and the arriving update alone. -/
structure WinningRule [DecidableEq X] (D : Dist X) (M : Set X) (k : ℕ) where
  live : Finset X → Finset X → Prop
  start : ∀ N, ∃ C, live N C
  valid : ∀ {N C}, live N C → Legal M k C ∧
    GlobalCover D M N C (liveQuota N.card k) 189
  move : ∀ {N C N'}, live N C → Change N N' →
    ∃ C', live N' C' ∧ Cost C C' ≤ 15

end MovingCenters
end

/-! Approximate enclosing balls and disjoint qualified groups. -/

noncomputable section
namespace MovingCenters

variable {X : Type*}

/-- Every nonempty finite population has a smallest feasible enclosing ball. -/
def Attains (D : Dist X) (M : Set X) : Prop :=
  ∀ G : Finset X, G.Nonempty →
    ∃ y ∈ M, ∃ R : ℝ, 0 ≤ R ∧ (∀ i ∈ G, D.d y i ≤ R) ∧
      ∀ z ∈ M, ∀ T : ℝ, 0 ≤ T → (∀ i ∈ G, D.d z i ≤ T) → R ≤ T

/-- An infimum of zero must be witnessed by some feasible site. -/
def ZeroAttained (D : Dist X) (M : Set X) : Prop :=
  ∀ x : X, (∀ ε : ℝ, 0 < ε → ∃ y ∈ M, D.d x y < ε) → ∃ y ∈ M, D.d x y = 0

/-- One fixed approximate enclosing ball for every finite group. -/
structure Balls (D : Dist X) (M : Set X) where
  site : Finset X → X
  radius : Finset X → ℝ
  mem : ∀ G, site G ∈ M
  nonneg : ∀ G, 0 ≤ radius G
  bound : ∀ G, ∀ i ∈ G, D.d (site G) i ≤ radius G
  approx : ∀ G, G.Nonempty → ∀ z ∈ M, ∀ R : ℝ, 0 ≤ R →
    (∀ i ∈ G, D.d z i ≤ R) → radius G ≤ (5 / 4 : ℝ) * R

variable {D : Dist X} {M : Set X}

def Qualified (B : Balls D M) (q : ℕ) (N G : Finset X) : Prop :=
  G ⊆ N ∧ G.card = q ∧ ∀ i ∈ G, ∀ H : Finset X, H ⊆ N → H.card = q → i ∈ H →
    B.radius G ≤ (3 / 2 : ℝ) * B.radius H

def Packing (B : Balls D M) (q : ℕ) (N : Finset X) (U : Finset (Finset X)) : Prop :=
  (∀ G ∈ U, Qualified B q N G) ∧
  ∀ G ∈ U, ∀ H ∈ U, G ≠ H → Disjoint G H

def Saturated (B : Balls D M) (q : ℕ) (N : Finset X) (U : Finset (Finset X)) : Prop :=
  Packing B q N U ∧ ∀ G, Qualified B q N G → ∃ H ∈ U, ∃ i ∈ G, i ∈ H

def Served (B : Balls D M) (C : Finset X) (U : Finset (Finset X)) : Prop :=
  ∀ G ∈ U, ∃ c ∈ C, D.d (B.site G) c ≤ 8 * B.radius G

end MovingCenters
end

noncomputable section
namespace MovingCenters

/-- Exact minima on singletons imply the zero-distance condition. -/
theorem Attains.zero {X : Type*} {D : Dist X} {M : Set X}
    (h : Attains D M) : ZeroAttained D M := by
  intro x hx
  obtain ⟨y, hy, R, _, hb, hl⟩ := h {x} (Finset.singleton_nonempty x)
  refine ⟨y, hy, le_antisymm ?_ (D.nonneg x y)⟩
  rw [D.symm]
  refine (hb x (by simp)).trans ?_
  by_contra! hr
  obtain ⟨z, hz, hd⟩ := hx R hr
  rw [D.symm] at hd
  exact hd.not_ge (hl z hz _ (D.nonneg z x) (by simp))

theorem finite_attains {X : Type*} (D : Dist X) (M : Finset X)
    (hm : M.Nonempty) : Attains D (↑M : Set X) := by
  classical
  intro G hG
  have hmax : ∀ y : X, ∃ R : ℝ, 0 ≤ R ∧
      (∀ i ∈ G, D.d y i ≤ R) ∧
      (∀ T : ℝ, (∀ i ∈ G, D.d y i ≤ T) → R ≤ T) := by
    intro y
    obtain ⟨i, hi, hmax⟩ := G.exists_max_image (fun i => D.d y i) hG
    exact ⟨D.d y i, D.nonneg y i, hmax, fun T hT => hT i hi⟩
  choose r hr using hmax
  obtain ⟨y, hy, hmin⟩ := M.exists_min_image r hm
  refine ⟨y, hy, r y, (hr y).1, (hr y).2.1, ?_⟩
  intro z hz T _ hT
  exact le_trans (hmin z hz) ((hr z).2.2 T hT)

#print axioms Attains.zero
#print axioms finite_attains

end MovingCenters
end

noncomputable section
namespace MovingCenters

private theorem approxBall {X : Type*} {D : Dist X} {M : Set X}
    (h : ZeroAttained D M) (hm : M.Nonempty) (G : Finset X) :
    ∃ y : X, ∃ r : ℝ, y ∈ M ∧ 0 ≤ r ∧ (∀ i ∈ G, D.d y i ≤ r) ∧
      (G.Nonempty → ∀ z ∈ M, ∀ R : ℝ, 0 ≤ R → (∀ i ∈ G, D.d z i ≤ R) →
        r ≤ (5 / 4 : ℝ) * R) := by
  obtain ⟨a, ha⟩ := hm
  by_cases hg : G.Nonempty
  · let S : Set ℝ := {r | 0 ≤ r ∧ ∃ y ∈ M, ∀ i ∈ G, D.d y i ≤ r}
    have hs : S.Nonempty := by
      obtain ⟨j, _, hj⟩ := G.exists_max_image (D.d a) hg
      exact ⟨D.d a j, D.nonneg a j, a, ha, hj⟩
    have hb : ∀ r ∈ S, 0 ≤ r := fun _ hr => hr.1
    have hlow : 0 ≤ sInf S := le_csInf hs hb
    rcases hlow.eq_or_lt with he | hp
    · obtain ⟨x, hx⟩ := hg
      have small (ε : ℝ) (hε : 0 < ε) : ∃ r ∈ S, r < ε :=
        exists_lt_of_csInf_lt hs (he.symm.trans_lt hε)
      obtain ⟨y, hy, hxy⟩ := h x (by
        intro ε hε
        obtain ⟨r, ⟨_, z, hz, hzG⟩, hr⟩ := small ε hε
        exact ⟨z, hz, (D.symm x z).trans_lt ((hzG x hx).trans_lt hr)⟩)
      refine ⟨y, 0, hy, le_rfl, ?_, ?_⟩
      · intro i hi
        have hxi : D.d x i ≤ 0 := by
          by_contra hn
          obtain ⟨r, ⟨_, z, _, hzG⟩, hr⟩ :=
            small (D.d x i / 2) (by linarith only [hn])
          linarith only [D.tri x z i, D.symm x z, hzG x hx, hzG i hi, hr]
        linarith only [D.tri y x i, D.symm y x, hxy, hxi]
      · intro _ _ _ R hR _
        linarith only [hR]
    · obtain ⟨r, ⟨hr, y, hy, hyG⟩, hlt⟩ :=
        exists_lt_of_csInf_lt hs (show sInf S < (5 / 4 : ℝ) * sInf S by linarith only [hp])
      refine ⟨y, r, hy, hr, hyG, ?_⟩
      intro _ z hz R hR hzG
      have hle : sInf S ≤ R := csInf_le ⟨0, hb⟩ (show R ∈ S from ⟨hR, z, hz, hzG⟩)
      linarith only [hlt, hle]
  · exact ⟨a, 0, ha, le_rfl, fun i hi => (hg ⟨i, hi⟩).elim, fun hG => (hg hG).elim⟩

theorem ZeroAttained.balls {X : Type*} {D : Dist X} {M : Set X}
    (h : ZeroAttained D M) (hm : M.Nonempty) : Nonempty (Balls D M) := by
  obtain ⟨y, hy⟩ := Classical.axiomOfChoice (approxBall h hm)
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice hy
  exact ⟨⟨y, r, fun G => (hr G).1, fun G => (hr G).2.1,
    fun G => (hr G).2.2.1, fun G => (hr G).2.2.2⟩⟩

#print axioms ZeroAttained.balls
end MovingCenters
end

/-! An obstruction already visible to a lone agent. -/

noncomputable section
namespace MovingCenters

variable {X : Type*} {D : Dist X} {M : Set X}

/-- Even a static finite response for each singleton, with any positive factor,
requires attaining all zero distances. The factor may depend on the agent. -/
theorem singleton_necessity
    (h : ∀ x : X, ∃ C : Finset X, C.Nonempty ∧ (∀ c ∈ C, c ∈ M) ∧
      ∃ b : ℝ, 0 < b ∧ ∀ y ∈ M, ∃ c ∈ C, D.d x c ≤ b * D.d x y) :
    ZeroAttained D M := by
  intro x hx
  obtain ⟨C, hn, hm, b, hb, hfair⟩ := h x
  obtain ⟨c, hc, hmin⟩ := C.exists_min_image (D.d x) hn
  refine ⟨c, hm c hc, le_antisymm ?_ (D.nonneg x c)⟩
  by_contra! hpos
  obtain ⟨y, hy, hd⟩ := hx (D.d x c / b) (div_pos hpos hb)
  obtain ⟨z, hz, hclose⟩ := hfair y hy
  have hlt := (lt_div_iff₀ hb).mp hd
  rw [mul_comm] at hlt
  exact hlt.not_ge ((hmin z hz).trans hclose)

#print axioms singleton_necessity

end MovingCenters
end

noncomputable section
namespace MovingCenters

variable {X : Type*} {D : Dist X} {M : Set X} {B : Balls D M} {q k : ℕ}
  {N : Finset X} {U : Finset (Finset X)}

theorem Packing.complete (hu : Packing B q N U) (hq : 0 < q) :
    ∃ V, U ⊆ V ∧ Saturated B q N V := by
  classical
  let candidates := N.powerset.powerset.filter fun W => U ⊆ W ∧ Packing B q N W
  have eligible (W : Finset (Finset X)) (hw : U ⊆ W) (hp : Packing B q N W) :
      W ∈ candidates := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hw, hp⟩
    exact fun G hG => Finset.mem_powerset.mpr (hp.1 G hG).1
  obtain ⟨V, hv, hmax⟩ := candidates.exists_max_image Finset.card
    ⟨U, eligible U (Finset.Subset.refl _) hu⟩
  obtain ⟨_, huv, hp⟩ := Finset.mem_filter.mp hv
  refine ⟨V, huv, hp, ?_⟩
  intro G hG
  by_contra hmiss
  have hd (H) (hH : H ∈ V) : Disjoint G H :=
    Finset.disjoint_left.mpr fun i hi hi' => hmiss ⟨H, hH, i, hi, hi'⟩
  have hnew : G ∉ V := by
    intro hg
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < G.card by rw [hG.2.1]; exact hq)
    exact hmiss ⟨G, hg, i, hi, hi⟩
  have hext : Packing B q N (insert G V) := by
    constructor
    · intro H hH
      rcases Finset.mem_insert.mp hH with rfl | h
      · exact hG
      · exact hp.1 H h
    · intro H hH K hK hne
      rcases Finset.mem_insert.mp hH with rfl | h
      · exact hd K (Finset.mem_of_mem_insert_of_ne hK hne.symm)
      rcases Finset.mem_insert.mp hK with rfl | hk
      · exact (hd H h).symm
      · exact hp.2 H h K hk hne
  have hle := hmax _ (eligible _ (huv.trans (Finset.subset_insert _ _)) hext)
  rw [Finset.card_insert_of_notMem hnew] at hle
  exact Nat.not_succ_le_self _ hle

theorem Packing.budget (hu : Packing B q N U) (hq : 0 < q) (hcap : N.card ≤ k * q) :
    U.card ≤ k := by
  classical
  have hd : (U : Set (Finset X)).PairwiseDisjoint id := by
    intro G hG H hH hne
    exact hu.2 G hG H hH hne
  have hsub : U.biUnion id ⊆ N :=
    Finset.biUnion_subset.mpr fun G hG => (hu.1 G hG).1
  apply Nat.le_of_mul_le_mul_right _ hq
  calc
    U.card * q = ∑ G ∈ U, G.card :=
      (Finset.sum_const_nat fun G hG => (hu.1 G hG).2.1).symm
    _ = (U.biUnion id).card := (Finset.card_biUnion hd).symm
    _ ≤ N.card := Finset.card_le_card hsub
    _ ≤ k * q := hcap

#print axioms Packing.complete
#print axioms Packing.budget

end MovingCenters
end

/-! Coverage by centers serving a saturated packing. -/

namespace MovingCenters

variable {X : Type*} {D : Dist X} {M : Set X} {B : Balls D M}
  {q : ℕ} {N C : Finset X} {U : Finset (Finset X)}

/-- A smallest counterexample must be qualified, since a smaller overlapping
group can serve its uncovered member via the point of intersection. -/
private theorem cover_group (hs : Saturated B q N U) (hc : Served B C U)
    {F : Finset X} (hF : F ⊆ N) (hFq : F.card = q) (x : X) (hx : x ∈ F) :
    ∃ c ∈ C, D.d x c ≤ 16 * B.radius F := by
  classical
  by_contra h
  let bad := (N.powersetCard q).filter fun G =>
    ∃ i ∈ G, ¬ ∃ c ∈ C, D.d i c ≤ 16 * B.radius G
  have hbad : F ∈ bad :=
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hF, hFq⟩, x, hx, h⟩
  obtain ⟨G, hG, hmin⟩ := Finset.exists_min_image bad B.radius ⟨F, hbad⟩
  obtain ⟨hG', i, hi, hfar⟩ := Finset.mem_filter.mp hG
  obtain ⟨hGN, hGq⟩ := Finset.mem_powersetCard.mp hG'
  have diam (j : X) (hj : j ∈ G) : D.d i j ≤ 2 * B.radius G := by
    have ht := D.tri i (B.site G) j
    rw [D.symm i (B.site G)] at ht
    linarith only [ht, B.bound G i hi, B.bound G j hj]
  have hg : Qualified B q N G := by
    refine ⟨hGN, hGq, ?_⟩
    intro j hj H hHN hHq hjH
    by_contra! hlt
    have hb : H ∈ bad := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hHN, hHq⟩, j, hjH, ?_⟩
      rintro ⟨c, hcC, hdist⟩
      apply hfar
      refine ⟨c, hcC, ?_⟩
      linarith only [D.tri i j c, diam j hj, hdist, hlt, B.nonneg H]
    linarith only [hmin H hb, hlt, B.nonneg H]
  obtain ⟨H, hHU, j, hj, hjH⟩ := hs.2 G hg
  have hrad := (hs.1.1 H hHU).2.2 j hjH G hGN hGq hj
  obtain ⟨c, hcC, hdist⟩ := hc H hHU
  apply hfar
  refine ⟨c, hcC, ?_⟩
  have ht := D.tri j (B.site H) c
  rw [D.symm j (B.site H)] at ht
  linarith only [D.tri i j c, diam j hj, ht, B.bound H j hjH, hdist, hrad, B.nonneg G]

theorem Saturated.cover (hs : Saturated B q N U) (hc : Served B C U) (hq : 0 < q) :
    GlobalCover D M N C q 21 := by
  intro T hT y hy R hR S hSN hSq hS
  obtain ⟨G, hG⟩ := Finset.powersetCard_nonempty.mpr hSq
  obtain ⟨hGS, hGq⟩ := Finset.mem_powersetCard.mp hG
  have hne : G.Nonempty := Finset.card_pos.mp (hGq.symm ▸ hq)
  have hrad := B.approx G hne y (hT y hy) R hR fun i hi => hS i (hGS hi)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨c, hcC, hd⟩ := cover_group hs hc (hGS.trans hSN) hGq x hx
  refine ⟨c, hcC, ?_⟩
  linarith only [D.tri y x c, hS x (hGS hx), hd, hrad]

#print axioms Saturated.cover
end MovingCenters

/-! All groups created by one update can use a common site. -/
noncomputable section
namespace MovingCenters

open Finset

variable {X : Type*} {D : Dist X} {M : Set X} {B : Balls D M}
  {q : ℕ} {N N' G H : Finset X} {U : Finset (Finset X)}

private theorem group_diam (B : Balls D M) {i j : X} (hi : i ∈ G) (hj : j ∈ G) :
    D.d i j ≤ 2 * B.radius G := by
  linarith only [D.tri i (B.site G) j, D.symm i (B.site G), B.bound G i hi, B.bound G j hj]

private theorem updated_near (B : Balls D M) {x : X} (hx : x ∈ G) :
    D.d x (B.site {x}) ≤ (5 / 4 : ℝ) * B.radius G := by
  rw [D.symm]
  refine (B.bound {x} x (by simp)).trans ?_
  apply B.approx {x} (singleton_nonempty x) _ (B.mem G) _ (B.nonneg G)
  simpa using B.bound G x hx

private theorem failure_witness (hs : G ⊆ N) (hc : G.card = q)
    (hbad : ¬ Qualified B q N G) :
    ∃ j ∈ G, ∃ J : Finset X, J ⊆ N ∧ J.card = q ∧ j ∈ J ∧ (3 / 2 : ℝ) * B.radius J < B.radius G := by
  by_contra h
  apply hbad
  refine ⟨hs, hc, ?_⟩
  intro j hj J hJ hn hjJ
  exact le_of_not_gt fun ht => h ⟨j, hj, J, hJ, hn, hjJ, ht⟩

variable [DecidableEq X]

private theorem remove_new {x : X} (h : G ⊆ insert x N) (hx : x ∉ G) : G ⊆ N := by
  intro i hi
  exact (mem_insert.mp (h hi)).resolve_left fun e => hx (e ▸ hi)

private theorem refill_insert {x : X}
    (hs : Saturated B q N U) (hh : Qualified B q (insert x N) H)
    (free : ∀ G ∈ U, Qualified B q (insert x N) G → Disjoint G H) :
    D.d (B.site H) (B.site {x}) ≤ 8 * B.radius H := by
  by_cases hx : x ∈ H
  · linarith only [D.tri (B.site H) x (B.site {x}), B.bound H x hx,
      updated_near B hx, B.nonneg H]
  have hsub := remove_new hh.1 hx
  have hN : N ⊆ insert x N := subset_insert _ _
  have hq : Qualified B q N H :=
    ⟨hsub, hh.2.1, fun i hi J hJ => hh.2.2 i hi J (hJ.trans hN)⟩
  obtain ⟨G, hg, i, hiH, hiG⟩ := hs.2 H hq
  have old := hs.1.1 G hg
  have lost : ¬ Qualified B q (insert x N) G :=
    fun h => disjoint_left.mp (free G hg h) hiG hiH
  obtain ⟨j, hjG, J, hJ, hcard, hjJ, hlt⟩ :=
    failure_witness (old.1.trans hN) old.2.1 lost
  have hxJ : x ∈ J := by
    by_contra hn
    exact (not_lt_of_ge (old.2.2 j hjG J (remove_new hJ hn) hcard hjJ)) hlt
  have hrel := old.2.2 i hiG H hsub hh.2.1 hiH
  linarith only [D.tri (B.site H) i (B.site {x}), D.tri i j (B.site {x}),
    D.tri j x (B.site {x}), B.bound H i hiH, group_diam B hiG hjG,
    group_diam B hjJ hxJ, updated_near B hxJ, hrel, hlt, B.nonneg H]

private theorem refill_delete {x : X}
    (hs : Saturated B q (insert x N) U) (hh : Qualified B q N H)
    (free : ∀ G ∈ U, Qualified B q N G → Disjoint G H) :
    D.d (B.site H) (B.site {x}) ≤ 8 * B.radius H := by
  have hN : N ⊆ insert x N := subset_insert _ _
  by_cases hq : Qualified B q (insert x N) H
  · obtain ⟨G, hg, i, hiH, hiG⟩ := hs.2 H hq
    have old := hs.1.1 G hg
    have hxG : x ∈ G := by
      by_contra hn
      have surv : Qualified B q N G :=
        ⟨remove_new old.1 hn, old.2.1, fun j hj J hJ => old.2.2 j hj J (hJ.trans hN)⟩
      exact disjoint_left.mp (free G hg surv) hiG hiH
    have hrel := old.2.2 i hiG H hq.1 hh.2.1 hiH
    linarith only [D.tri (B.site H) i (B.site {x}), D.tri i x (B.site {x}),
      B.bound H i hiH, group_diam B hiG hxG, updated_near B hxG, hrel, B.nonneg H]
  · obtain ⟨i, hiH, J, hJ, hcard, hiJ, hlt⟩ :=
      failure_witness (hh.1.trans hN) hh.2.1 hq
    have hxJ : x ∈ J := by
      by_contra hn
      exact (not_lt_of_ge (hh.2.2 i hiH J (remove_new hJ hn) hcard hiJ)) hlt
    linarith only [D.tri (B.site H) i (B.site {x}), D.tri i x (B.site {x}),
      B.bound H i hiH, group_diam B hiJ hxJ, updated_near B hxJ, hlt, B.nonneg H]

/-- The site is chosen before the new groups and works for all of them. -/
theorem Saturated.refill_site (hs : Saturated B q N U) (hc : Change N N') :
    ∃ p ∈ M, ∀ H, Qualified B q N' H →
      (∀ G ∈ U, Qualified B q N' G → Disjoint G H) → D.d (B.site H) p ≤ 8 * B.radius H := by
  rcases hc with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩
  · exact ⟨B.site {x}, B.mem _, fun _ => refill_insert hs⟩
  · exact ⟨B.site {x}, B.mem _, fun _ => refill_delete hs⟩

#print axioms Saturated.refill_site
end MovingCenters
end

/-! The fixed-quota strategy under one insertion or deletion. -/
noncomputable section
namespace MovingCenters

open Finset

variable {X : Type*} [DecidableEq X] {D : Dist X} {M : Set X}
  {B : Balls D M} {k q : ℕ} {N N' C : Finset X} {U : Finset (Finset X)}

/-- Complete the image of the serving map to exactly k distinct feasible sites.
Several groups may be served by the same site. -/
private theorem serve_image (B : Balls D M) (hc : Legal M k C) (hcU : U.card ≤ k)
    (f : Finset X → X) (hf : ∀ G ∈ U, f G ∈ M ∧ D.d (B.site G) (f G) ≤ 8 * B.radius G) :
    ∃ E, Legal M k E ∧ Served B E U ∧ Cost C E ≤ Cost C (U.image f) := by
  let T := U.image f
  have ht : T.card ≤ k := card_image_le.trans hcU
  obtain ⟨E, hcard, hE, hTE, hcost⟩ := fill hc.1
    (subset_union_left (s₁ := C) (s₂ := T)) subset_union_right ht
  refine ⟨E, ⟨hcard, ?_⟩, ?_, hcost⟩
  · intro x hx
    rcases mem_union.mp (hE hx) with h | h
    · exact hc.2 _ h
    obtain ⟨G, hg, rfl⟩ := mem_image.mp h
    exact (hf G hg).1
  · intro G hg
    exact ⟨f G, hTE (mem_image_of_mem f hg), (hf G hg).2⟩

private def Ready (B : Balls D M) (k q : ℕ) (N C : Finset X) : Prop :=
  0 < q ∧ Legal M k C ∧ ∃ U, Saturated B q N U ∧ Served B C U

private theorem ready_initial (B : Balls D M) (hc : Legal M k C)
    (hq : 0 < q) (hcap : N.card ≤ k * q) :
    ∃ E, Ready B k q N E := by
  have hnil : Packing B q N ∅ := by simp [Packing]
  obtain ⟨U, _, hu⟩ := hnil.complete hq
  have sites : ∀ G ∈ U, B.site G ∈ M ∧ D.d (B.site G) (B.site G) ≤ 8 * B.radius G := by
    intro G hg
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < G.card by rw [(hu.1.1 G hg).2.1]; exact hq)
    refine ⟨B.mem G, ?_⟩
    linarith only [D.tri (B.site G) i (B.site G), D.symm (B.site G) i, B.bound G i hi, B.nonneg G]
  obtain ⟨E, he, hserve, _⟩ := serve_image B hc (hu.1.budget hq hcap) B.site sites
  exact ⟨E, hq, he, U, hu, hserve⟩

private theorem ready_change (h : Ready B k q N C) (hc : Change N N')
    (hcap : N'.card ≤ k * q) : ∃ E, Ready B k q N' E ∧ Cost C E ≤ 1 := by
  classical
  obtain ⟨hq, hlegal, U, hu, served⟩ := h
  obtain ⟨p, hp, hnew⟩ := hu.refill_site hc
  let W := U.filter (Qualified B q N')
  have hw : Packing B q N' W := by
    constructor
    · exact fun _ hg => (mem_filter.mp hg).2
    · exact fun G hg H hh => hu.1.2 G (mem_filter.mp hg).1 H (mem_filter.mp hh).1
  obtain ⟨V, hwv, hv⟩ := hw.complete hq
  have choice : ∀ G, ∃ c, G ∈ V →
      c ∈ M ∧ D.d (B.site G) c ≤ 8 * B.radius G ∧ (c ∈ C ∨ c = p) := by
    intro G
    by_cases hG : G ∈ W
    · obtain ⟨c, hcC, hnear⟩ := served G (mem_filter.mp hG).1
      exact ⟨c, fun _ => ⟨hlegal.2 c hcC, hnear, Or.inl hcC⟩⟩
    refine ⟨p, fun hg => ⟨hp, hnew G (hv.1.1 G hg) ?_, Or.inr rfl⟩⟩
    intro H hH hqual
    have hwH : H ∈ W := mem_filter.mpr ⟨hH, hqual⟩
    exact hv.1.2 H (hwv hwH) G hg (fun e => hG (e ▸ hwH))
  let f := fun G => Classical.choose (choice G)
  have hf : ∀ G ∈ V, f G ∈ M ∧ D.d (B.site G) (f G) ≤ 8 * B.radius G ∧
      (f G ∈ C ∨ f G = p) := fun G => Classical.choose_spec (choice G)
  obtain ⟨E, he, hserve, cost⟩ := serve_image B hlegal (hv.1.budget hq hcap) f
    (fun G hg => ⟨(hf G hg).1, (hf G hg).2.1⟩)
  refine ⟨E, ⟨hq, he, V, hv, hserve⟩, cost.trans ?_⟩
  have hsub : V.image f \ C ⊆ {p} := by
    intro c hmem
    obtain ⟨him, hnot⟩ := mem_sdiff.mp hmem
    obtain ⟨G, hg, rfl⟩ := mem_image.mp him
    exact mem_singleton.mpr ((hf G hg).2.2.resolve_left hnot)
  exact (card_le_card hsub).trans (by simp)

/-- The single-site repair satisfies the same coverage invariant at the next population. -/
theorem online_fixed (hk : 0 < k) (seed : ∃ E, Legal M k E) (hmin : ZeroAttained D M) :
    Nonempty (FixedRule D M k) := by
  obtain ⟨C, hc⟩ := seed
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < C.card by rw [hc.1]; exact hk)
  obtain ⟨B⟩ := hmin.balls ⟨x, hc.2 x hx⟩
  refine ⟨⟨Ready B k, fun _ hq _ hcap => ready_initial B hc hq hcap, ?_,
    fun h hc hcap => ready_change h hc hcap⟩⟩
  rintro q N E ⟨hq, he, U, hu, hs⟩
  exact ⟨he, hu.cover hs hq⟩

#print axioms online_fixed
end MovingCenters
end
