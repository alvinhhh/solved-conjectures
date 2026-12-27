import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-! Rank-PJR+ on a single-peaked axis. Voter and candidate labels start at zero. -/
namespace PeakExchange

open Finset

abbrev Seats := Finset ℕ

def Interval (I : Seats) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ∀ x : ℕ, a ≤ x → x ≤ b → x ∈ I

/-- Only nesting and the interval condition on the top sets are needed. -/
structure Profile where
  n : ℕ
  m : ℕ
  k : ℕ
  voters : 0 < n
  seats : 0 < k
  capacity : k ≤ m
  top : ℕ → ℕ → Seats
  bounded : ∀ v < n, ∀ r, top v r ⊆ range m
  mono : ∀ v < n, ∀ {r s}, r ≤ s → top v r ⊆ top v s
  axis : ∀ v < n, ∀ r, Interval (top v r)

/-- The first r names of a strict single-peaked ranking have cardinality min r m. -/
def Strict (p : Profile) : Prop :=
  ∀ v < p.n, ∀ r, (p.top v r).card = min r p.m

def RankPlus (p : Profile) (W : Seats) : Prop :=
  ∀ (S : Seats), S ⊆ range p.n → ∀ r c l : ℕ, 1 ≤ l → l ≤ p.k →
    p.n * l ≤ p.k * S.card → c ∉ W → (∀ v ∈ S, c ∈ p.top v r) →
    l ≤ (W ∩ S.biUnion (fun v => p.top v r)).card

structure Demand where
  r : ℕ
  c : ℕ
  I : Seats
  G : Seats

structure Realized (p : Profile) (d : Demand) : Prop where
  voters : d.G ⊆ range p.n
  names : d.I ⊆ range p.m
  axis : Interval d.I
  center : d.c ∈ d.I
  supports : ∀ v ∈ d.G, d.c ∈ p.top v d.r
  inside : ∀ v ∈ d.G, p.top v d.r ⊆ d.I

structure Fails (p : Profile) (F : Seats) (d : Demand) : Prop extends Realized p d where
  omitted : d.c ∉ F
  mass : p.n * ((F ∩ d.I).card + 1) ≤ p.k * d.G.card

def First (p : Profile) (F : Seats) (d : Demand) : Prop :=
  Fails p F d ∧ ∀ e, Fails p F e → d.r ≤ e.r

def Settled (p : Profile) (F : Seats) (r : ℕ) : Prop :=
  ∀ d, Fails p F d → r ≤ d.r

structure Good (p : Profile) (W : Seats) : Prop where
  names : W ⊆ range p.m
  size : W.card = p.k
  plus : RankPlus p W

def Covers (p : Profile) (r : ℕ) (T U : Seats) : Prop :=
  T ⊆ range p.n ∧ ∀ v ∈ T, p.top v r ⊆ U

/-- A count that reserves one quota for each fixed seat still outside U. -/
def Budget (p : Profile) (F : Seats) (r : ℕ) : Prop :=
  ∀ T U, Covers p r T U → p.k * T.card + p.n * (F \ U).card ≤ p.n * p.k

def change (W : Seats) (x y : ℕ) : Seats := insert y (W.erase x)

def Adj (W Z : Seats) : Prop := (W \ Z).card = 1 ∧ (Z \ W).card = 1

inductive Walk (p : Profile) : Seats → Seats → ℕ → Prop
  | stay {A} : Good p A → Walk p A A 0
  | step {A B C t} : Good p A → Adj A B → Walk p B C t → Walk p A C (t + 1)

def gap (x q : ℕ) := (x - q) + (q - x)

def potential (W : Seats) (q : ℕ) : ℕ := ∑ x ∈ W, gap x q

/-- The first vacant position from x towards q, allowing q itself. -/
structure Near (W : Seats) (q x y : ℕ) : Prop where
  vacant : y ∉ W
  toward : (q ≤ y ∧ y < x) ∨ (x < y ∧ y ≤ q)
  full : ∀ z, (y < z ∧ z < x) ∨ (x < z ∧ z < y) → z ∈ W

def segment (x c : ℕ) : Seats :=
  (range (max x c + 1)).filter (fun i => min x c ≤ i)

theorem mem_segment {x c z : ℕ} :
    z ∈ segment x c ↔ (x ≤ z ∧ z ≤ c) ∨ (c ≤ z ∧ z ≤ x) := by
  simp only [segment, mem_filter, mem_range]
  omega

def Strong (p : Profile) (W : Seats) (x : ℕ) (d : Demand) : Prop :=
  d.c = x ∧ p.n * ((W ∩ d.I).card + 1) ≤ p.k * d.G.card

/-- A witness against moving x to the nearest vacancy towards q. -/
structure Block (p : Profile) (W : Seats) (q r x : ℕ) (d : Demand) : Prop
    extends Realized p d where
  late : r ≤ d.r
  seat : x ∈ d.I
  center_free : d.c = x ∨ d.c ∉ W
  outward : (q < x ∧ x ≤ d.c) ∨ (d.c ≤ x ∧ x < q)
  mass : p.n * (W ∩ d.I).card ≤ p.k * d.G.card
  ordinary : ¬ Strong p W x d → ∃ y, Near W q x y ∧ y ∉ d.I

def piece (D : ℕ → Demand) (x : ℕ) : Seats := segment x (D x).c

structure Sweep (p : Profile) (W : Seats) (q r : ℕ) (J : Seats) (D : ℕ → Demand) : Prop where
  winner : J ⊆ W
  block : ∀ x ∈ J, Block p W q r x (D x)
  separate : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → Disjoint (piece D x) (piece D y)

noncomputable def broken (J : Seats) (D : ℕ → Demand) (U : Seats) : Seats := by
  classical
  exact J.filter fun x => (D x).c ∈ U ∧ ¬ piece D x ⊆ U

theorem mem_broken {J : Seats} {D : ℕ → Demand} {U : Seats} {x : ℕ} :
    x ∈ broken J D U ↔ x ∈ J ∧ (D x).c ∈ U ∧ ¬ piece D x ⊆ U := by
  classical
  simp only [broken, mem_filter]

/-- Each partially covered segment reserves n-1 units, with an extra unit
once q has been covered. -/
noncomputable def debt (p : Profile) (W : Seats) (q : ℕ) (J : Seats)
    (D : ℕ → Demand) (U : Seats) : ℕ :=
  p.n * (W ∩ U).card + (p.n - 1) * (broken J D U).card + (if q ∈ U then 1 else 0)

end PeakExchange

/-! ## Voter groups and interval demands -/

namespace PeakExchange

open Finset

private theorem group_interval {p : Profile} {S : Seats} {r c : ℕ}
    (hS : S ⊆ range p.n) (hc : ∀ v ∈ S, c ∈ p.top v r) :
    Interval (S.biUnion (fun v => p.top v r)) := by
  intro a ha b hb x hax hxb
  obtain ⟨v, hv, hav⟩ := mem_biUnion.mp ha
  obtain ⟨w, hw, hbw⟩ := mem_biUnion.mp hb
  by_cases hxc : x ≤ c
  · exact mem_biUnion.mpr ⟨v, hv,
      p.axis v (mem_range.mp (hS hv)) r a hav c (hc v hv) x hax hxc⟩
  · exact mem_biUnion.mpr ⟨w, hw,
      p.axis w (mem_range.mp (hS hw)) r c (hc w hw) b hbw x
        (by omega) hxb⟩

theorem no_failure_iff (p : Profile) (W : Seats) :
    (∀ d, ¬ Fails p W d) ↔ RankPlus p W := by
  classical
  constructor
  · intro hn S hS r c l hl hk hmass hfree hc
    by_contra hcount
    have hsmall : (W ∩ S.biUnion (fun v => p.top v r)).card + 1 ≤ l := by
      omega
    have hSne : S.Nonempty := by
      apply card_pos.mp
      by_contra hcard
      have hzero : S.card = 0 := by omega
      have hpos : 0 < p.n * l := Nat.mul_pos p.voters (by omega)
      simp only [hzero, Nat.mul_zero] at hmass
      omega
    obtain ⟨v, hv⟩ := hSne
    let d : Demand := ⟨r, c, S.biUnion (fun v => p.top v r), S⟩
    apply hn d
    exact {
      voters := hS
      names := by
        intro x hx
        obtain ⟨w, hw, hxw⟩ := mem_biUnion.mp hx
        exact p.bounded w (mem_range.mp (hS hw)) r hxw
      axis := group_interval hS hc
      center := mem_biUnion.mpr ⟨v, hv, hc v hv⟩
      supports := hc
      inside := by
        intro w hw x hx
        exact mem_biUnion.mpr ⟨w, hw, hx⟩
      omitted := hfree
      mass := (Nat.mul_le_mul_left p.n hsmall).trans hmass
    }
  · intro hp d hd
    have hG : d.G.card ≤ p.n := by
      simpa only [card_range] using card_le_card hd.voters
    have hmass : p.n * ((W ∩ d.I).card + 1) ≤ p.k * p.n :=
      hd.mass.trans (Nat.mul_le_mul_left p.k hG)
    have hk : (W ∩ d.I).card + 1 ≤ p.k := by
      by_contra hbad
      have hstep : p.k + 1 ≤ (W ∩ d.I).card + 1 := by omega
      have hmul := Nat.mul_le_mul_left p.n hstep
      nlinarith [p.voters]
    have hquota := hp d.G hd.voters d.r d.c ((W ∩ d.I).card + 1)
      (by omega) hk hd.mass hd.omitted hd.supports
    have hcount : (W ∩ d.G.biUnion (fun v => p.top v d.r)).card ≤
        (W ∩ d.I).card := by
      apply card_le_card
      intro x hx
      obtain ⟨hxW, hxU⟩ := mem_inter.mp hx
      obtain ⟨v, hv, hxv⟩ := mem_biUnion.mp hxU
      exact mem_inter.mpr ⟨hxW, hd.inside v hv hxv⟩
    omega

theorem pick_first {p : Profile} {F : Seats} (h : ¬ RankPlus p F) :
    ∃ d, First p F d := by
  classical
  have hex : ∃ d, Fails p F d := by
    by_contra hn
    apply h
    apply (no_failure_iff p F).mp
    intro d hd
    exact hn ⟨d, hd⟩
  have hr : ∃ r, ∃ d, Fails p F d ∧ d.r = r := by
    obtain ⟨d, hd⟩ := hex
    exact ⟨d.r, d, hd, rfl⟩
  obtain ⟨d, hd, hdr⟩ := Nat.find_spec hr
  refine ⟨d, hd, ?_⟩
  intro e he
  calc
    d.r = Nat.find hr := hdr
    _ ≤ e.r := Nat.find_min' hr ⟨e, he, rfl⟩

theorem plus_mono {p : Profile} {A B : Seats} (h : RankPlus p A)
    (hab : A ⊆ B) : RankPlus p B := by
  intro S hS r c l hl hk hmass hfree hc
  have hfreeA : c ∉ A := fun hcA => hfree (hab hcA)
  apply (h S hS r c l hl hk hmass hfreeA hc).trans
  apply card_le_card
  intro x hx
  obtain ⟨hxA, hxU⟩ := mem_inter.mp hx
  exact mem_inter.mpr ⟨hab hxA, hxU⟩

end PeakExchange

/-! ## The cost of fixing winners -/

namespace PeakExchange
open Finset

variable {p : Profile} {T U F W : Seats} {r s : ℕ} {d : Demand}

theorem covers_earlier (hc : Covers p s T U) (hrs : r ≤ s) : Covers p r T U :=
  ⟨hc.1, fun v hv => (p.mono v (mem_range.mp (hc.1 hv)) hrs).trans (hc.2 v hv)⟩

theorem covers_add (hc : Covers p d.r T U) (hd : Realized p d) :
    Covers p d.r (T ∪ d.G) (U ∪ d.I) := by
  refine ⟨union_subset hc.1 hd.voters, ?_⟩
  intro v hv a ha
  rcases mem_union.mp hv with h | h
  · exact mem_union_left _ (hc.2 v h ha)
  · exact mem_union_right _ (hd.inside v h ha)

theorem budget_later (hb : Budget p F r) (hrs : r ≤ s) : Budget p F s :=
  fun T U ht => hb T U (covers_earlier ht hrs)

theorem budget_empty (p : Profile) (r : ℕ) : Budget p ∅ r := by
  intro T U hT
  have ht := card_le_card hT.1
  rw [card_range] at ht
  simpa [Nat.mul_comm] using Nat.mul_le_mul_left p.k ht

theorem budget_insert (hb : Budget p F d.r) (hf : Fails p F d) :
    Budget p (insert d.c F) d.r := by
  intro T U ht
  by_cases hc : d.c ∈ U
  · have he : insert d.c F \ U = F \ U := by
      ext a
      simp only [mem_sdiff, mem_insert]
      grind
    rw [he]
    exact hb _ _ ht
  have disj : Disjoint T d.G := disjoint_left.mpr fun v hv hg =>
    hc (ht.2 v hv (hf.supports v hg))
  have hz := hb _ _ (covers_add ht hf.toRealized)
  rw [card_union_of_disjoint disj, Nat.mul_add] at hz
  have hs : insert d.c F \ U ⊆ insert d.c ((F \ (U ∪ d.I)) ∪ (F ∩ d.I)) := by
    intro a ha
    simp only [mem_insert, mem_sdiff, mem_union, mem_inter] at ha ⊢
    tauto
  have he := (card_le_card hs).trans (card_insert_le _ _)
  have hle := he.trans (Nat.add_le_add_right (card_union_le _ _) 1)
  have hm := Nat.mul_le_mul_left p.n hle
  rw [Nat.add_assoc, Nat.mul_add] at hm
  have hm' := hf.mass
  omega

theorem budget_clash (hw : Good p W) (hf : F ⊆ W) (hq : d.c ∉ W)
    (hb : Budget p (insert d.c F) d.r) (ht : Covers p d.r T U)
    (hc : W \ F ⊆ U)
    (hn : p.n * (W ∩ U).card + (if d.c ∈ U then 1 else 0) ≤ p.k * T.card) :
    False := by
  have he : F \ U = W \ U := by
    ext a
    simp only [mem_sdiff]
    exact ⟨fun h => ⟨hf h.1, h.2⟩, fun h =>
      ⟨Classical.byContradiction fun h' => h.2 (hc (mem_sdiff.mpr ⟨h.1, h'⟩)), h.2⟩⟩
  have hsize : (F \ U).card + (W ∩ U).card = p.k := by
    rw [he, card_sdiff_add_card_inter, hw.size]
  have hsum := congrArg (p.n * ·) hsize
  rw [Nat.mul_add] at hsum
  have b := hb T U ht
  by_cases h : d.c ∈ U
  · simp only [h, ↓reduceIte] at hn
    have hs : F \ U ⊆ insert d.c F \ U :=
      fun _ ha => mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp ha).1, (mem_sdiff.mp ha).2⟩
    have hm := Nat.mul_le_mul_left p.n (card_le_card hs)
    omega
  · simp only [h, ↓reduceIte] at hn
    have hs : insert d.c F \ U = insert d.c (F \ U) := by
      ext a
      simp only [mem_sdiff, mem_insert]
      grind
    have hnot : d.c ∉ F \ U := fun ha => hq (hf (mem_sdiff.mp ha).1)
    rw [hs, card_insert_of_notMem hnot, Nat.mul_add, Nat.mul_one] at b
    have hv := p.voters
    omega

end PeakExchange

/-! ## Witnesses against a move -/

namespace PeakExchange

open Finset

theorem near_exists {W : Seats} {q x : ℕ} (h : q ∉ W) (hx : x ∈ W) :
    ∃ y, Near W q x y := by
  have hq : q ∈ segment x q \ W :=
    mem_sdiff.mpr ⟨mem_segment.mpr (by omega), h⟩
  obtain ⟨y, hy, hmin⟩ := exists_min_image (segment x q \ W) (gap x) ⟨q, hq⟩
  obtain ⟨hyseg, hyfree⟩ := mem_sdiff.mp hy
  have hypos := mem_segment.mp hyseg
  have hne : y ≠ x := fun e => hyfree (e.symm ▸ hx)
  refine ⟨y, hyfree, by omega, ?_⟩
  intro z hz
  by_contra hzfree
  have hzseg : z ∈ segment x q := mem_segment.mpr (by omega)
  have hle := hmin z (mem_sdiff.mpr ⟨hzseg, hzfree⟩)
  unfold gap at hle
  omega

private theorem outward_of_vacancy {W : Seats} {q x y : ℕ} {d : Demand}
    (hne : Near W q x y) (hi : Interval d.I) (hx : x ∈ d.I) (hc : d.c ∈ d.I)
    (hfree : d.c ∉ W) (hy : y ∉ d.I) :
    (q < x ∧ x ≤ d.c) ∨ (d.c ≤ x ∧ x < q) := by
  have hgap := mt (hne.full d.c) hfree
  rcases hne.toward with hl | hr
  · have hlt : y < d.c := by
      by_contra! h
      exact hy (hi d.c hc x hx y h hl.2.le)
    omega
  · have hlt : d.c < y := by
      by_contra! h
      exact hy (hi x hx d.c hc y hr.1.le h)
    omega

theorem block_of_failure {p : Profile} {F W : Seats} {q x y r : ℕ} {d : Demand}
    (hok : ∀ e, ¬ Fails p W e) (hF : F ⊆ W) (hx : x ∈ W \ F)
    (hne : Near W q x y) (hs : Settled p F r) (bad : Fails p (change W x y) d) :
    Block p W q r x d := by
  have keep : ∀ {z}, z ∈ W → z ≠ x → z ∈ change W x y :=
    fun hz hzx => mem_insert_of_mem (mem_erase.mpr ⟨hzx, hz⟩)
  have hsub : F ⊆ change W x y := by
    intro z hz
    exact keep (hF hz) (fun e => (mem_sdiff.mp hx).2 (e ▸ hz))
  have late : r ≤ d.r := by
    apply hs d
    refine ⟨bad.toRealized, fun hc => bad.omitted (hsub hc), ?_⟩
    have hcard := card_le_card (inter_subset_inter hsub (Subset.refl d.I))
    exact (Nat.mul_le_mul_left _ (Nat.succ_le_succ hcard)).trans bad.mass
  have free : d.c ≠ x → d.c ∉ W := fun h hc => bad.omitted (keep hc h)
  have old : (W ∩ d.I).card ≤ (change W x y ∩ d.I).card → Strong p W x d := by
    intro hcard
    have hm := (Nat.mul_le_mul_left _ (Nat.succ_le_succ hcard)).trans bad.mass
    refine ⟨?_, hm⟩
    by_contra h
    exact hok d ⟨bad.toRealized, free h, hm⟩
  have seat : x ∈ d.I := by
    by_contra hxi
    have hcard : (W ∩ d.I).card ≤ (change W x y ∩ d.I).card := by
      apply card_le_card
      intro z hz
      obtain ⟨hw, hi⟩ := mem_inter.mp hz
      exact mem_inter.mpr ⟨keep hw (fun e => hxi (e ▸ hi)), hi⟩
    exact hxi ((old hcard).1 ▸ bad.center)
  let T := W.erase x ∩ d.I
  have bound : (W ∩ d.I).card ≤ T.card + 1 := by
    apply le_trans _ (card_insert_le x T)
    apply card_le_card
    intro z hz
    obtain ⟨hw, hi⟩ := mem_inter.mp hz
    by_cases e : z = x
    · exact mem_insert.mpr (Or.inl e)
    · exact mem_insert_of_mem (mem_inter.mpr ⟨mem_erase.mpr ⟨e, hw⟩, hi⟩)
  have sub : T ⊆ change W x y ∩ d.I := by
    intro z hz
    obtain ⟨hw, hi⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨mem_insert_of_mem hw, hi⟩
  have ordinary : ¬ Strong p W x d → y ∉ d.I := by
    intro weak hy
    apply weak
    apply old
    have hyt : y ∉ T := fun ht => hne.vacant (mem_erase.mp (mem_inter.mp ht).1).2
    apply bound.trans
    rw [← card_insert_of_notMem hyt]
    exact card_le_card (insert_subset (mem_inter.mpr ⟨mem_insert_self _ _, hy⟩) sub)
  have hm := bound.trans (Nat.succ_le_succ (card_le_card sub))
  refine ⟨bad.toRealized, late, seat, or_iff_not_imp_left.mpr free, ?_,
    (Nat.mul_le_mul_left _ hm).trans bad.mass, fun weak => ⟨y, hne, ordinary weak⟩⟩
  by_cases e : d.c = x
  · have ht := hne.toward
    omega
  · exact outward_of_vacancy hne bad.axis seat bad.center (free e) (ordinary (fun s => e s.1))

end PeakExchange

/-! ## Disjoint segments covering the movable winners -/

namespace PeakExchange

open Finset

private theorem separate_outward {p : Profile} {W : Seats} {q r x y : ℕ}
    {D : ℕ → Demand} (hx : Block p W q r x (D x)) (hy : Block p W q r y (D y))
    (hgap : gap x q ≤ gap y q) (hout : y ∉ piece D x) :
    Disjoint (piece D x) (piece D y) := by
  refine disjoint_left.mpr ?_
  intro z hzx hzy
  simp only [piece, mem_segment] at hout hzx hzy
  unfold gap at hgap
  rcases hx.outward with hx' | hx' <;> rcases hy.outward with hy' | hy' <;> omega

private theorem choose_sweep_subset {p : Profile} {W M : Seats} {q r : ℕ}
    {D : ℕ → Demand} (hw : M ⊆ W) (hb : ∀ x ∈ M, Block p W q r x (D x)) :
    ∃ J, J ⊆ M ∧ Sweep p W q r J D ∧ (∀ z ∈ M, ∃ x ∈ J, z ∈ piece D x) := by
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    rcases M.eq_empty_or_nonempty with hM | hM
    · subst M
      exact ⟨∅, Subset.rfl, ⟨hw, hb, by simp⟩, by simp⟩
    obtain ⟨x, hx, hmin⟩ := exists_min_image M (fun a => gap a q) hM
    have hsub : M \ piece D x ⊆ M := fun _ hy => (mem_sdiff.mp hy).1
    have hlt : M \ piece D x ⊂ M := by
      refine ⟨hsub, fun h => (mem_sdiff.mp (h hx)).2 ?_⟩
      exact mem_segment.mpr (by omega)
    obtain ⟨J, hJ, hs, hc⟩ := ih _ hlt (hsub.trans hw) (fun y hy => hb y (hsub hy))
    have hnew : insert x J ⊆ M := insert_subset hx (hJ.trans hsub)
    have hsep : ∀ y ∈ J, Disjoint (piece D x) (piece D y) := by
      intro y hy
      obtain ⟨hym, hout⟩ := mem_sdiff.mp (hJ hy)
      exact separate_outward (hb x hx) (hb y hym) (hmin y hym) hout
    refine ⟨insert x J, hnew, ⟨hnew.trans hw, fun y hy => hb y (hnew hy), ?_⟩, ?_⟩
    · intro a ha b hb' hab
      rcases mem_insert.mp ha with hax | haJ
      · subst a
        exact hsep b ((mem_insert.mp hb').resolve_left (Ne.symm hab))
      rcases mem_insert.mp hb' with hbx | hbJ
      · subst b
        exact (hsep a haJ).symm
      exact hs.separate a haJ b hbJ hab
    · intro z hz
      by_cases hzx : z ∈ piece D x
      · exact ⟨x, mem_insert_self _ _, hzx⟩
      obtain ⟨y, hy, hzy⟩ := hc z (mem_sdiff.mpr ⟨hz, hzx⟩)
      exact ⟨y, mem_insert_of_mem hy, hzy⟩

theorem choose_sweep {p : Profile} {W M : Seats} {q r : ℕ} {D : ℕ → Demand}
    (hw : M ⊆ W) (hb : ∀ x ∈ M, Block p W q r x (D x)) :
    ∃ J, Sweep p W q r J D ∧ (∀ z ∈ M, ∃ x ∈ J, z ∈ piece D x) := by
  obtain ⟨J, _, hs, hc⟩ := choose_sweep_subset hw hb
  exact ⟨J, hs, hc⟩

end PeakExchange

/-! ## Partial coverage of segments -/

open Finset

namespace PeakExchange

variable {p : Profile} {W J : Seats} {q r x : ℕ} {D : ℕ → Demand}

private theorem piece_inside {I : Seats} {z : ℕ} (hi : Interval I)
    (hz : z ∈ I) (hc : (D z).c ∈ I) : piece D z ⊆ I := by
  intro t ht
  rcases mem_segment.mp ht with h | h
  · exact hi _ hz _ hc t h.1 h.2
  · exact hi _ hc _ hz t h.1 h.2

/-- A segment newly broken by adding I has its anchor inside I. -/
private theorem new_link {U I : Seats} {z : ℕ}
    (hz : z ∈ broken J D (U ∪ I) \ broken J D U) :
    z ∈ J ∧ (D z).c ∈ I ∧ ¬ piece D z ⊆ I := by
  obtain ⟨hb, hold⟩ := mem_sdiff.mp hz
  obtain ⟨hj, hc, hn⟩ := mem_broken.mp hb
  refine ⟨hj, ?_, fun hs => hn (hs.trans subset_union_right)⟩
  rcases mem_union.mp hc with hu | hi
  · exact (hold (mem_broken.mpr ⟨hj, hu, fun hs => hn (hs.trans subset_union_left)⟩)).elim
  · exact hi

/-- The seat of a segment leaving I lies strictly between q and every point of I. -/
private theorem exit_side {I : Seats} {z : ℕ} (hi : Interval I)
    (b : Block p W q r z (D z)) (hc : (D z).c ∈ I) (hn : ¬ piece D z ⊆ I) :
    (D z).c ∉ W ∧ ∀ t ∈ I,
      (q < z ∧ z < t ∧ z ≤ (D z).c) ∨ ((D z).c ≤ z ∧ t < z ∧ z < q) := by
  have ho : z ∉ I := fun hz => hn (piece_inside hi hz hc)
  constructor
  · exact b.center_free.resolve_left (fun he => ho (he ▸ hc))
  intro t ht
  rcases b.outward with ⟨hq, hz⟩ | ⟨hz, hq⟩
  · exact Or.inl ⟨hq, lt_of_not_ge (fun h => ho (hi _ ht _ hc _ h hz)), hz⟩
  · exact Or.inr ⟨hz, lt_of_not_ge (fun h => ho (hi _ hc _ ht _ hz h)), hq⟩

theorem links_ordinary (h : Sweep p W q r J D) (hx : x ∈ J)
    (hn : ¬ Strong p W x (D x)) (U : Seats) :
    q ∉ (D x).I ∧ broken J D (U ∪ (D x).I) ⊆ (broken J D U).erase x := by
  have b := h.block x hx
  obtain ⟨y, hy, hout⟩ := b.ordinary hn
  constructor
  · intro hq
    apply hout
    rcases hy.toward with ⟨l, u⟩ | ⟨l, u⟩
    · exact b.axis _ hq _ b.seat _ l u.le
    · exact b.axis _ b.seat _ hq _ l.le u
  intro z hz
  have hne : z ≠ x := by
    rintro rfl
    exact (mem_broken.mp hz).2.2
      ((piece_inside b.axis b.seat b.center).trans subset_union_right)
  refine mem_erase.mpr ⟨hne, ?_⟩
  by_contra hold
  obtain ⟨hj, hc, hn'⟩ := new_link (mem_sdiff.mpr ⟨hz, hold⟩)
  obtain ⟨hfree, hside⟩ := exit_side b.axis (h.block z hj) hc hn'
  have hmiss : x ∉ piece D z := by
    exact fun hm => disjoint_left.mp (h.separate z hj x hx hne) hm
      (mem_segment.mpr (by omega))
  -- Disjointness puts the vacant anchor strictly before x on the sweep.
  -- It must then be closer to x than the first vacancy y, which is impossible.
  rw [piece, mem_segment] at hmiss
  apply hfree
  apply hy.full
  have ht := hy.toward
  rcases hside x b.seat with ⟨hq, hzx, hzc⟩ | ⟨hcz, hxz, hq⟩
  · have hcy : y < (D z).c :=
      lt_of_not_ge fun hle => hout (b.axis _ hc _ b.seat _ hle (by omega))
    omega
  · have hcy : (D z).c < y :=
      lt_of_not_ge fun hle => hout (b.axis _ b.seat _ hc _ (by omega) hle)
    omega

theorem links_strong (h : Sweep p W q r J D) (hx : x ∈ J)
    (_hs : Strong p W x (D x)) (U : Seats) :
    (broken J D (U ∪ (D x).I)).card ≤ (broken J D U).card + 1 := by
  let A := broken J D (U ∪ (D x).I)
  let B := broken J D U
  have hone : (A \ B).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨hja, hca, hna⟩ := new_link ha
    obtain ⟨hjb, hcb, hnb⟩ := new_link hb
    have hi := (h.block x hx).axis
    have ea := (exit_side hi (h.block a hja) hca hna).2 _ hcb
    have eb := (exit_side hi (h.block b hjb) hcb hnb).2 _ hca
    by_contra hne
    have hd := disjoint_left.mp (h.separate a hja b hjb hne)
    -- One of the two anchors must lie in the other segment.
    have hab : (D a).c ∉ piece D b := fun hm => hd (mem_segment.mpr (by omega)) hm
    have hba : (D b).c ∉ piece D a := fun hm => hd hm (mem_segment.mpr (by omega))
    rw [piece, mem_segment] at hab hba
    omega
  have hsub : A ⊆ B ∪ (A \ B) := by
    intro a ha
    by_cases hb : a ∈ B
    · exact mem_union_left _ hb
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ha, hb⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hone _))

end PeakExchange

/-! ## Counting the new voters -/

open Finset

namespace PeakExchange

variable {p : Profile} {W J T U : Seats} {q r x : ℕ} {D : ℕ → Demand}

private theorem overlap_bound {d : Demand} (hW : Good p W) (hb : Realized p d)
    (ht : Covers p d.r T U) (hc : d.c ∉ W) :
    p.k * (T ∩ d.G).card < p.n * (((W ∩ U) ∩ (W ∩ d.I)).card + 1) := by
  let S := T ∩ d.G
  let B := (W ∩ U) ∩ (W ∩ d.I)
  have hS : S ⊆ range p.n := fun _ hv => ht.1 (mem_inter.mp hv).1
  have hsub : W ∩ S.biUnion (fun v => p.top v d.r) ⊆ B := by
    intro a ha
    obtain ⟨hw, hu⟩ := mem_inter.mp ha
    obtain ⟨v, hv, hav⟩ := mem_biUnion.mp hu
    obtain ⟨hvt, hvg⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨hw, ht.2 v hvt hav⟩,
      mem_inter.mpr ⟨hw, hb.inside v hvg hav⟩⟩
  apply lt_of_not_ge
  intro hm
  have hcap : B.card + 1 ≤ p.k := by
    have hsize : S.card ≤ p.n := (card_le_card hS).trans (card_range p.n).le
    apply Nat.le_of_mul_le_mul_left _ p.voters
    exact hm.trans ((Nat.mul_le_mul_left p.k hsize).trans_eq (Nat.mul_comm p.k p.n))
  have hl := hW.plus S hS d.r d.c (B.card + 1) (Nat.succ_pos _) hcap hm hc
    (fun v hv => hb.supports v (mem_inter.mp hv).2)
  exact Nat.not_succ_le_self B.card (hl.trans (card_le_card hsub))

private theorem weighted_union (a : ℕ) (S V : Seats) :
    a * (S ∪ V).card + a * (S ∩ V).card = a * S.card + a * V.card := by
  rw [← Nat.mul_add, card_union_add_card_inter, Nat.mul_add]

theorem count_step (hW : Good p W) (h : Sweep p W q r J D) (hx : x ∈ J)
    (hn : ¬ piece D x ⊆ U) (ht : Covers p (D x).r T U)
    (hd : debt p W q J D U ≤ p.k * T.card)
    (ho : ¬ Strong p W x (D x) → q ∉ (D x).I ∧
      broken J D (U ∪ (D x).I) ⊆ (broken J D U).erase x)
    (hs : Strong p W x (D x) →
      (broken J D (U ∪ (D x).I)).card ≤ (broken J D U).card + 1) :
    debt p W q J D (U ∪ (D x).I) ≤ p.k * (T ∪ (D x).G).card := by
  have hb := h.block x hx
  have hsingle (he : (D x).c = x) : (D x).c ∉ U := by
    intro hc
    apply hn
    intro a ha
    rw [he] at hc
    rw [piece, mem_segment, he] at ha
    have : a = x := by omega
    exact this.symm ▸ hc
  have hdis (hc : (D x).c ∉ U) : p.k * (T ∩ (D x).G).card = 0 := by
    have he : T ∩ (D x).G = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨hvt, hvg⟩ := mem_inter.mp hv
      exact hc (ht.2 v hvt (hb.supports v hvg))
    simp [he]
  have hv := weighted_union p.k T (D x).G
  have hw := weighted_union p.n (W ∩ U) (W ∩ (D x).I)
  have he : W ∩ (U ∪ (D x).I) = (W ∩ U) ∪ (W ∩ (D x).I) := by
    ext a
    simp only [mem_inter, mem_union, and_or_left]
  unfold debt at hd ⊢
  rw [he]
  by_cases hstrong : Strong p W x (D x)
  · have hz := hdis (hsingle hstrong.1)
    have hm := hstrong.2
    rw [Nat.mul_add, Nat.mul_one] at hm
    have hcost := Nat.mul_le_mul_left (p.n - 1) (hs hstrong)
    rw [Nat.mul_add, Nat.mul_one] at hcost
    have hnpos := p.voters
    split_ifs at hd ⊢ <;> omega
  · obtain ⟨hq, hbroken⟩ := ho hstrong
    simp only [mem_union, hq, or_false]
    have hm := hb.mass
    by_cases hc : (D x).c ∈ U
    · have hfree := hb.center_free.resolve_left (fun he => hsingle he hc)
      have hover := overlap_bound hW hb.toRealized ht hfree
      rw [Nat.mul_add, Nat.mul_one] at hover
      have hmem := mem_broken.mpr ⟨hx, hc, hn⟩
      have hdrop := (Nat.add_le_add_right (card_le_card hbroken) 1).trans_eq
        (card_erase_add_one hmem)
      have hcost := Nat.mul_le_mul_left (p.n - 1) hdrop
      rw [Nat.mul_add, Nat.mul_one] at hcost
      omega
    · have hz := hdis hc
      have hcost := Nat.mul_le_mul_left (p.n - 1)
        (card_le_card (hbroken.trans (erase_subset _ _)))
      omega

end PeakExchange

/-! ## Reverse rank order -/

namespace PeakExchange

open Finset

variable {p : Profile} {W J : Seats} {q r : ℕ} {D : ℕ → Demand}

/-- Add the blocking groups from highest rank number to lowest. When the whole
segment is already covered, its group is unnecessary. -/
private theorem cover_sweep (hw : Good p W) (h : Sweep p W q r J D)
    (S : Seats) (hs : S ⊆ J) (a : ℕ) (ha : ∀ x ∈ S, a ≤ (D x).r) :
    ∃ T U, Covers p a T U ∧ (∀ x ∈ S, piece D x ⊆ U) ∧
      debt p W q J D U ≤ p.k * T.card := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨x, hx, hm⟩ := exists_min_image S (fun z => (D z).r) hne
      have hJ := hs hx
      have hb := h.block x hJ
      obtain ⟨T, U, ht, hp, hd⟩ := ih (S.erase x) (erase_ssubset hx)
        ((erase_subset x S).trans hs) (D x).r (fun y hy => hm y (mem_of_mem_erase hy))
      by_cases he : piece D x ⊆ U
      · refine ⟨T, U, covers_earlier ht (ha _ hx), ?_, hd⟩
        intro y hy
        by_cases hyx : y = x
        · exact hyx.symm ▸ he
        · exact hp y (mem_erase.mpr ⟨hyx, hy⟩)
      · refine ⟨T ∪ (D x).G, U ∪ (D x).I,
          covers_earlier (covers_add ht hb.toRealized) (ha _ hx), ?_,
          count_step hw h hJ he ht hd (fun hn => links_ordinary h hJ hn U)
            (fun hn => links_strong h hJ hn U)⟩
        intro y hy
        by_cases hyx : y = x
        · subst y
          intro z hz
          apply mem_union_right
          rcases mem_segment.mp hz with h' | h'
          · exact hb.axis x hb.seat _ hb.center z h'.1 h'.2
          · exact hb.axis _ hb.center x hb.seat z h'.1 h'.2
        · exact (hp y (mem_erase.mpr ⟨hyx, hy⟩)).trans subset_union_left
    · have hzero : broken J D ∅ = ∅ := by
        ext u
        simp [mem_broken]
      refine ⟨∅, ∅, ⟨empty_subset _, by simp⟩, ?_, ?_⟩
      · intro x hx
        exact (hne ⟨x, hx⟩).elim
      · simp [debt, hzero]

/-- The full sweep pays for every covered winner, with a positive surplus
if the desired candidate has also been covered. -/
theorem reverse_count (hw : Good p W) (h : Sweep p W q r J D) :
    ∃ T U, Covers p r T U ∧ (∀ x ∈ J, piece D x ⊆ U) ∧
      p.n * (W ∩ U).card + (if q ∈ U then 1 else 0) ≤ p.k * T.card := by
  obtain ⟨T, U, ht, hp, hd⟩ :=
    cover_sweep hw h J (Subset.refl _) r (fun x hx => (h.block x hx).late)
  refine ⟨T, U, ht, hp, ?_⟩
  unfold debt at hd
  omega

end PeakExchange

/-! ## Walks and the distance potential -/

namespace PeakExchange

open Finset

variable {p : Profile} {F W Y Z : Seats} {x y q a b : ℕ}

theorem walk_join (h : Walk p W Y a) (g : Walk p Y Z b) : Walk p W Z (a + b) := by
  induction h with
  | stay hw => simpa using g
  | step hw hadj htail ih =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        Walk.step hw hadj (ih g)

private theorem walk_start (h : Walk p W Y a) : Good p W := by
  cases h with
  | stay hw => exact hw
  | step hw _ _ => exact hw

theorem walk_back (h : Walk p W Y a) : Walk p Y W a := by
  induction h with
  | stay hw => exact Walk.stay hw
  | step hw hadj htail ih =>
      have hone := Walk.step (walk_start htail) ⟨hadj.2, hadj.1⟩ (Walk.stay hw)
      simpa using walk_join ih hone

theorem potential_bound (hw : Good p W) (hq : q < p.m) :
    potential W q ≤ p.k * (p.m - 1) := by
  calc
    potential W q ≤ ∑ _x ∈ W, (p.m - 1) := by
      apply Finset.sum_le_sum
      intro x hx
      have hxm : x < p.m := mem_range.mp (hw.names hx)
      dsimp [gap]
      omega
    _ = p.k * (p.m - 1) := by simp [hw.size]

theorem nearer_move (hw : Good p W) (hf : F ⊆ W) (hx : x ∈ W \ F)
    (hq : q < p.m) (hy : Near W q x y) (hp : RankPlus p (change W x y)) :
    Good p (change W x y) ∧ F ⊆ change W x y ∧ Adj W (change W x y) ∧
      potential (change W x y) q < potential W q := by
  have hxW : x ∈ W := (mem_sdiff.mp hx).1
  have hxF : x ∉ F := (mem_sdiff.mp hx).2
  have hxy : x ≠ y := by
    intro h
    exact hy.vacant (h ▸ hxW)
  have hyErase : y ∉ W.erase x := by
    intro h
    exact hy.vacant (mem_of_mem_erase h)
  have hgood : Good p (change W x y) := by
    refine ⟨?_, ?_, hp⟩
    · intro z hz
      rcases mem_insert.mp hz with hzy | hzErase
      · subst z
        apply mem_range.mpr
        have hxm : x < p.m := mem_range.mp (hw.names hxW)
        rcases hy.toward with ht | ht <;> omega
      · exact hw.names (mem_of_mem_erase hzErase)
    · rw [change, card_insert_of_notMem hyErase, card_erase_of_mem hxW, hw.size]
      have hk := p.seats
      omega
  have hfixed : F ⊆ change W x y := by
    intro z hz
    apply mem_insert_of_mem
    apply mem_erase.mpr
    refine ⟨?_, hf hz⟩
    intro hzx
    exact hxF (hzx ▸ hz)
  have hleft : W \ change W x y = {x} := by
    ext z
    constructor
    · intro hz
      have hzW := (mem_sdiff.mp hz).1
      have hzN := (mem_sdiff.mp hz).2
      apply mem_singleton.mpr
      by_contra hzx
      exact hzN (mem_insert_of_mem (mem_erase.mpr ⟨hzx, hzW⟩))
    · intro hz
      have hzx := mem_singleton.mp hz
      subst z
      exact mem_sdiff.mpr ⟨hxW, by simp [change, hxy]⟩
  have hright : change W x y \ W = {y} := by
    ext z
    constructor
    · intro hz
      have hzChange := (mem_sdiff.mp hz).1
      have hzN := (mem_sdiff.mp hz).2
      rcases mem_insert.mp hzChange with hzy | hzErase
      · exact mem_singleton.mpr hzy
      · exact False.elim (hzN (mem_of_mem_erase hzErase))
    · intro hz
      have hzy := mem_singleton.mp hz
      subst z
      exact mem_sdiff.mpr ⟨mem_insert_self _ _, hy.vacant⟩
  have hadj : Adj W (change W x y) := by
    constructor
    · rw [hleft]
      exact card_singleton x
    · rw [hright]
      exact card_singleton y
  have hsumW : gap x q + potential (W.erase x) q = potential W q := by
    have hxErase : x ∉ W.erase x := by simp
    calc
      gap x q + potential (W.erase x) q =
          potential (insert x (W.erase x)) q := by
        simp only [potential, sum_insert hxErase]
      _ = potential W q := by rw [insert_erase hxW]
  have hsumChange : potential (change W x y) q =
      gap y q + potential (W.erase x) q := by
    simp only [potential, change, sum_insert hyErase]
  have hgap : gap y q < gap x q := by
    rcases hy.toward with ht | ht <;> dsimp [gap] <;> omega
  refine ⟨hgood, hfixed, hadj, ?_⟩
  omega

end PeakExchange

/-! ## Making room for a fixed winner -/

namespace PeakExchange

open Finset

variable {p : Profile} {F W : Seats} {d : Demand}

/-- If all available moves were blocked, the disjoint segments of a sweep
would cover every unfixed seat. Their voter count would exceed the budget. -/
theorem legal_step (hw : Good p W) (hf : F ⊆ W) (hq : d.c ∉ W)
    (hs : Settled p F d.r) (hb : Budget p (insert d.c F) d.r) :
    ∃ x ∈ W \ F, ∃ y, Near W d.c x y ∧ RankPlus p (change W x y) := by
  by_contra hn
  have hall : ∀ x, ∃ e, x ∈ W \ F → Block p W d.c d.r x e := by
    intro x
    by_cases hx : x ∈ W \ F
    · obtain ⟨y, hy⟩ := near_exists hq (mem_sdiff.mp hx).1
      have hbad : ¬ RankPlus p (change W x y) := fun h => hn ⟨x, hx, y, hy, h⟩
      obtain ⟨e, he⟩ := pick_first hbad
      exact ⟨e, fun _ => block_of_failure ((no_failure_iff p W).mpr hw.plus)
        hf hx hy hs he.1⟩
    · exact ⟨d, fun h => (hx h).elim⟩
  let D : ℕ → Demand := fun x => Classical.choose (hall x)
  have hblocks : ∀ x ∈ W \ F, Block p W d.c d.r x (D x) :=
    fun x => Classical.choose_spec (hall x)
  obtain ⟨J, hj, hc⟩ := choose_sweep sdiff_subset hblocks
  obtain ⟨T, U, ht, hp, hd⟩ := reverse_count hw hj
  apply budget_clash hw hf hq hb ht _ hd
  intro z hz
  obtain ⟨x, hx, hz'⟩ := hc z hz
  exact hp x hx hz'

private theorem descend (hs : Settled p F d.r) (hb : Budget p (insert d.c F) d.r)
    (hc : d.c < p.m) (b : ℕ) (hw : Good p W) (hf : F ⊆ W)
    (hp : potential W d.c ≤ b) :
    ∃ V t, Good p V ∧ insert d.c F ⊆ V ∧ Walk p W V t ∧ t ≤ b := by
  induction b generalizing W with
  | zero =>
    by_cases hq : d.c ∈ W
    · exact ⟨W, 0, hw, insert_subset hq hf, .stay hw, le_rfl⟩
    obtain ⟨x, hx, y, hy, hr⟩ := legal_step hw hf hq hs hb
    have hlt := (nearer_move hw hf hx hc hy hr).2.2.2
    omega
  | succ b ih =>
    by_cases hq : d.c ∈ W
    · exact ⟨W, 0, hw, insert_subset hq hf, .stay hw, Nat.zero_le _⟩
    obtain ⟨x, hx, y, hy, hr⟩ := legal_step hw hf hq hs hb
    obtain ⟨hw', hf', ha, hlt⟩ := nearer_move hw hf hx hc hy hr
    obtain ⟨V, t, hv, ht, path, hbound⟩ := ih hw' hf' (by omega)
    exact ⟨V, t + 1, hv, ht, .step hw ha path, Nat.succ_le_succ hbound⟩

theorem install (h : First p F d) (hb : Budget p (insert d.c F) d.r)
    (hw : Good p W) (hf : F ⊆ W) :
    ∃ V t, Good p V ∧ insert d.c F ⊆ V ∧ Walk p W V t ∧ t ≤ p.k * (p.m - 1) := by
  have hc := mem_range.mp (h.1.names h.1.center)
  exact descend h.2 hb hc _ hw hf (potential_bound hw hc)

end PeakExchange

/-! ## Completions of a sufficient set -/

namespace PeakExchange
open Finset
variable {p : Profile} {F W V : Seats}

private theorem change_adj {W : Seats} {x z : ℕ}
    (hx : x ∈ W) (hz : z ∉ W) : Adj W (change W x z) := by
  have hxz : x ≠ z := by
    intro h
    exact hz (h ▸ hx)
  have hleft : W \ change W x z = {x} := by
    ext a
    simp only [change, mem_sdiff, mem_insert, mem_erase, mem_singleton]
    constructor
    · rintro ⟨ha, hb⟩
      by_contra hax
      exact hb (Or.inr ⟨hax, ha⟩)
    · intro hax
      subst a
      exact ⟨hx, by simp [hxz]⟩
  have hright : change W x z \ W = {z} := by
    ext a
    simp only [change, mem_sdiff, mem_insert, mem_erase, mem_singleton]
    constructor
    · rintro ⟨ha, hb⟩
      rcases ha with h | h
      · exact h
      · exact (hb h.2).elim
    · intro haz
      subst a
      exact ⟨Or.inl rfl, hz⟩
  exact ⟨by rw [hleft]; simp, by rw [hright]; simp⟩

theorem completions (hmono : ∀ A, F ⊆ A → RankPlus p A)
    (hW : Good p W) (hV : Good p V) (hfw : F ⊆ W) (hfv : F ⊆ V) :
    Walk p W V (W \ V).card := by
  classical
  generalize hd : (W \ V).card = d
  induction d using Nat.strong_induction_on generalizing W with
  | h d ih =>
    by_cases hd0 : d = 0
    · have hWV : W ⊆ V := sdiff_eq_empty_iff_subset.mp
        (card_eq_zero.mp (by omega))
      have hEq : W = V := eq_of_subset_of_card_le hWV (by
        rw [hV.size, hW.size])
      subst d
      subst V
      simpa using (Walk.stay hW)
    · have hpos : 0 < (W \ V).card := by omega
      obtain ⟨x, hx⟩ := card_pos.mp hpos
      obtain ⟨hxW, hxV⟩ := mem_sdiff.mp hx
      have hsame : (V \ W).card = (W \ V).card :=
        card_sdiff_comm (hV.size.trans hW.size.symm)
      obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (V \ W).card by
        rw [hsame]
        exact hpos)
      obtain ⟨hzV, hzW⟩ := mem_sdiff.mp hz
      let U := change W x z
      have hFU : F ⊆ U := by
        intro a ha
        have hax : a ≠ x := by
          intro h
          subst a
          exact hxV (hfv ha)
        exact mem_insert_of_mem (mem_erase.mpr ⟨hax, hfw ha⟩)
      have hzErase : z ∉ W.erase x := by
        intro hz'
        exact hzW (mem_of_mem_erase hz')
      have hU : Good p U := by
        refine ⟨?_, ?_, hmono U hFU⟩
        · intro a ha
          rcases mem_insert.mp ha with haz | haW
          · subst a
            exact hV.names hzV
          · exact hW.names (mem_of_mem_erase haW)
        · change (insert z (W.erase x)).card = p.k
          rw [card_insert_of_notMem hzErase, card_erase_of_mem hxW, hW.size]
          have hk := p.seats
          omega
      have hdiff : U \ V = (W \ V).erase x := by
        ext a
        simp only [U, change, mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨ha, haV⟩
          rcases ha with haz | ⟨hax, haW⟩
          · subst a
            exact (haV hzV).elim
          · exact ⟨hax, haW, haV⟩
        · rintro ⟨hax, haW, haV⟩
          exact ⟨Or.inr ⟨hax, haW⟩, haV⟩
      have hsmaller : (U \ V).card + 1 = d := by
        rw [hdiff, card_erase_of_mem hx]
        omega
      have hrec : Walk p U V (U \ V).card :=
        ih (U \ V).card (by omega) hU hFU rfl
      have hstep := Walk.step hW (change_adj hxW hzW) hrec
      simpa only [hsmaller] using hstep

theorem extend_selection (hmono : ∀ A, F ⊆ A → RankPlus p A)
    (hf : F ⊆ range p.m) (hs : F.card ≤ p.k) :
    ∃ V, Good p V ∧ F ⊆ V := by
  obtain ⟨V, hFV, hVnames, hVsize⟩ := exists_subsuperset_card_eq hf hs
    (show p.k ≤ (range p.m).card by simpa using p.capacity)
  exact ⟨V, ⟨hVnames, hVsize, hmono V hFV⟩, hFV⟩

end PeakExchange

/-! ## Existence and the exchange bound -/

namespace PeakExchange
open Finset

variable {p : Profile} {F : Seats} {r : ℕ}

private theorem failures_shrink {A B : Seats} {e : Demand}
    (hab : A ⊆ B) (he : Fails p B e) : Fails p A e := by
  refine ⟨he.toRealized, fun h => he.omitted (hab h), ?_⟩
  have hsub : A ∩ e.I ⊆ B ∩ e.I := fun _ h =>
    mem_inter.mpr ⟨hab (mem_inter.mp h).1, (mem_inter.mp h).2⟩
  exact (Nat.mul_le_mul_left p.n (Nat.succ_le_succ (card_le_card hsub))).trans he.mass

private theorem fixed_bound (hb : Budget p F r) : F.card ≤ p.k := by
  have h := hb ∅ ∅ ⟨empty_subset _, by simp⟩
  apply Nat.le_of_mul_le_mul_left _ p.voters
  simpa using h

/-- The first failing rank defines a common next seat for both endpoints.
If no demand fails, the two completions can be joined directly. -/
theorem fixed_prefix (t : ℕ) (hf : F ⊆ range p.m) (hs : Settled p F r)
    (hb : Budget p F r) (ht : p.k ≤ F.card + t) :
    (∃ W, Good p W ∧ F ⊆ W) ∧
    ∀ W V, Good p W → Good p V → F ⊆ W → F ⊆ V →
      ∃ l, Walk p W V l ∧ l ≤ t * (2 * (p.k * (p.m - 1))) + p.k := by
  induction t using Nat.strong_induction_on generalizing F r with
  | h t ih =>
    by_cases hp : RankPlus p F
    · have hmono : ∀ A, F ⊆ A → RankPlus p A := fun _ h => plus_mono hp h
      refine ⟨extend_selection hmono hf (fixed_bound hb), ?_⟩
      intro W V hw hv fw fv
      refine ⟨_, completions hmono hw hv fw fv, ?_⟩
      have hwc : (W \ V).card ≤ W.card := card_le_card sdiff_subset
      rw [hw.size] at hwc
      omega
    obtain ⟨d, hd⟩ := pick_first hp
    have hr := hs _ hd.1
    have hb' := budget_insert (budget_later hb hr) hd.1
    have hsub : F ⊆ insert d.c F := subset_insert _ _
    have hs' : Settled p (insert d.c F) d.r :=
      fun e he => hd.2 e (failures_shrink hsub he)
    have hf' : insert d.c F ⊆ range p.m := insert_subset (hd.1.names hd.1.center) hf
    have hsize := fixed_bound hb'
    rw [card_insert_of_notMem hd.1.omitted] at hsize
    have ht' : p.k ≤ (insert d.c F).card + (t - 1) := by
      rw [card_insert_of_notMem hd.1.omitted]
      omega
    obtain ⟨⟨W, hw, fw⟩, hj⟩ := ih (t - 1) (by omega) hf' hs' hb' ht'
    refine ⟨⟨W, hw, hsub.trans fw⟩, ?_⟩
    intro A B ha hB fa fb
    obtain ⟨A', a, ha', fa', pA, ca⟩ := install hd hb' ha fa
    obtain ⟨B', b, hB', fb', pB, cb⟩ := install hd hb' hB fb
    obtain ⟨C, pc, cc⟩ := hj A' B' ha' hB' fa' fb'
    refine ⟨_, walk_join (walk_join pA pc) (walk_back pB), ?_⟩
    have ht0 : t = (t - 1) + 1 := by omega
    conv_rhs => lhs; lhs; rw [ht0]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Rank-PJR+ committees exist, and any two are connected by exact
one-for-one exchanges. This includes every strict single-peaked profile.
No restriction on the relative ordering of different voters is needed. -/
theorem rank_plus_connected (p : Profile) :
    (∃ W, Good p W) ∧
    ∀ W V, Good p W → Good p V →
      ∃ l, Walk p W V l ∧ l ≤ 2 * p.k ^ 2 * (p.m - 1) + p.k := by
  obtain ⟨⟨W, hw, _⟩, hj⟩ := fixed_prefix p.k (empty_subset _) (r := 0)
    (fun _ _ => Nat.zero_le _) (budget_empty p 0) (by simp)
  refine ⟨⟨W, hw⟩, ?_⟩
  intro A B ha hb
  obtain ⟨l, hpath, hbound⟩ := hj A B ha hb (empty_subset _) (empty_subset _)
  refine ⟨l, hpath, ?_⟩
  simpa only [pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hbound

end PeakExchange
