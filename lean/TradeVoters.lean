import TradeExtension
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq

/-!
# Shift-minimal winners and distinct types in omission coordinates

Only the first t coordinates matter. Larger prefix sums of omissions
correspond to weaker coalitions.
-/

namespace RowTradeTest.Game

open Finset

variable {r t : ℕ} (G : Game r t)

theorem cf_loses_iff_not_wins (x : Profile) : G.Loses x ↔ ¬ G.Wins x := by
  constructor
  · rintro hl ⟨q,hq⟩
    obtain ⟨j,hj,hlt⟩ := hl q
    exact (not_lt_of_ge (hq j hj)) hlt
  · intro hn q
    by_contra h
    exact hn ⟨q, fun j hj => le_of_not_gt (fun hlt => h ⟨j,hj,hlt⟩)⟩

theorem cf_wins_of_prefix_le {x y : Profile} (hy : G.Wins y)
    (h : ∀ j < t, prefixSum x j ≤ prefixSum y j) : G.Wins x := by
  obtain ⟨q,hq⟩ := hy
  exact ⟨q,fun j hj => (h j hj).trans (hq j hj)⟩

theorem cf_wins_of_le {x y : Profile} (hy : G.Wins y)
    (h : ∀ i < t, x i ≤ y i) : G.Wins x := by
  apply G.cf_wins_of_prefix_le hy
  intro j hj
  exact sum_le_sum fun i hi => h i (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi)) hj)

/-- Every feasible strict weakening of a shift-minimal winner loses. -/
def CFMinimal (x : Profile) : Prop :=
  Feasible t G.cap x ∧ G.Wins x ∧
  ∀ y : Profile, Feasible t G.cap y →
    (∀ j < t, prefixSum x j ≤ prefixSum y j) →
    (∃ j < t, prefixSum x j < prefixSum y j) → G.Loses y

theorem cf_minimal_iff_row (x : Profile) :
    G.CFMinimal x ↔ ∃ q, ∀ i < t, x i = G.row q i := by
  constructor
  · rintro ⟨_,⟨q,hq⟩,hmin⟩
    have he : ∀ j < t, prefixSum x j = prefixSum (G.row q) j := by
      intro j hj
      refine le_antisymm (hq j hj) (le_of_not_gt fun hlt => ?_)
      have hl := hmin _ (G.legal q) hq ⟨j,hj,hlt⟩
      exact (G.cf_loses_iff_not_wins _).mp hl (G.row_wins q)
    refine ⟨q,?_⟩
    intro i hi
    cases i with
    | zero => simpa [prefixSum] using he 0 hi
    | succ i =>
      have hprev := he i (by omega)
      have hnow := he (i+1) hi
      unfold prefixSum at hprev hnow
      rw [sum_range_succ x (i+1), sum_range_succ (G.row q) (i+1)] at hnow
      omega
  · rintro ⟨q,hq⟩
    have he : ∀ j < t, prefixSum x j = prefixSum (G.row q) j := by
      intro j hj
      exact sum_congr rfl fun i hi =>
        hq i (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi)) hj)
    refine ⟨?_,⟨q,fun j hj => (he j hj).le⟩,?_⟩
    · intro i hi
      rw [hq i hi]
      exact G.legal q i hi
    · rintro y _ hy ⟨j,hj,hlt⟩ p
      by_cases hp : p = q
      · subst p
        exact ⟨j,hj,(he j hj).symm.trans_lt hlt⟩
      obtain ⟨k,hk,hlt'⟩ := G.antichain q p (Ne.symm hp)
      exact ⟨k,hk,hlt'.trans_le ((he k hk).symm.trans_le (hy k hk))⟩

/-- Replace a participant of type a by one of type b. -/
def cfSwap (x : Profile) (a b : ℕ) : Profile := fun i =>
  x i + (if a = i then 1 else 0) - (if b = i then 1 else 0)

private theorem cf_prefix_swap (x : Profile) (a b j : ℕ) :
    prefixSum (cfSwap x a b) j =
      prefixSum x j + (if a ≤ j then 1 else 0) - (if b ≤ j then 1 else 0) := by
  simp [prefixSum,cfSwap,sum_add_distrib,sum_sub_distrib,Finset.sum_ite_eq,
    Nat.lt_succ_iff]

private theorem cf_swap_feasible {n x : Profile} {a b : ℕ} (hx : Feasible t n x)
    (ha : x a < n a) (hb : 0 < x b) : Feasible t n (cfSwap x a b) := by
  intro i hi
  have h := hx i hi
  unfold cfSwap
  split_ifs <;> subst_vars <;> omega

theorem cf_stronger_swap {x : Profile} {a b : ℕ} (hab : a ≤ b) (hx : G.Wins x) :
    G.Wins (cfSwap x b a) := by
  apply G.cf_wins_of_prefix_le hx
  intro j _
  rw [cf_prefix_swap]
  split_ifs <;> omega

private theorem cf_weaken_row {q : Fin r} {a b : ℕ} (hab : a < b) (hb : b < t)
    (ha : G.row q a < G.cap a) (hp : 0 < G.row q b) :
    Feasible t G.cap (cfSwap (G.row q) a b) ∧ G.Loses (cfSwap (G.row q) a b) := by
  have hf := cf_swap_feasible (G.legal q) ha hp
  have hm := (G.cf_minimal_iff_row (G.row q)).mpr ⟨q,fun _ _ => rfl⟩
  refine ⟨hf,hm.2.2 _ hf ?_ ⟨a,hab.trans hb,?_⟩⟩
  · intro j _
    rw [cf_prefix_swap]
    split_ifs <;> omega
  · rw [cf_prefix_swap]
    split_ifs <;> omega

theorem cf_boundary (i : ℕ) (hi : i+1 < t) :
    ∃ q, Feasible t G.cap (G.row q) ∧ G.Wins (G.row q) ∧
      Feasible t G.cap (cfSwap (G.row q) i (i+1)) ∧ G.Loses (cfSwap (G.row q) i (i+1)) := by
  obtain ⟨q,ha,hb⟩ := G.boundary i hi
  exact ⟨q,G.legal q,G.row_wins q,G.cf_weaken_row (Nat.lt_succ_self i) hi ha hb⟩

/-- Every pair of distinct types admits a strict witness. If the boundary
row contains all players of type j, first strengthen it by replacing one
of those players by a player of type i+1. -/
theorem cf_strict_types {i j : ℕ} (hij : i < j) (hjt : j < t) :
    ∃ x : Profile, Feasible t G.cap x ∧ G.Wins x ∧
      Feasible t G.cap (cfSwap x i j) ∧ G.Loses (cfSwap x i j) := by
  have hi : i+1 < t := by omega
  obtain ⟨q,ha,hb⟩ := G.boundary i hi
  by_cases h : 0 < G.row q j
  · exact ⟨_,G.legal q,G.row_wins q,G.cf_weaken_row hij hjt ha h⟩
  have hcap : G.row q j < G.cap j := lt_of_le_of_lt (le_of_not_gt h) (G.positive j hjt)
  have he : cfSwap (cfSwap (G.row q) j (i+1)) i j = cfSwap (G.row q) i (i+1) := by
    funext k
    unfold cfSwap
    omega
  refine ⟨_,cf_swap_feasible (G.legal q) hcap hb,
    G.cf_stronger_swap (show i+1 ≤ j by omega) (G.row_wins q),?_⟩
  rw [he]
  exact G.cf_weaken_row (Nat.lt_succ_self i) hi ha hb

/-- Zero omissions represent the grand coalition, full omissions the empty one. -/
theorem cf_endpoints (ht : 2 ≤ t) : G.Wins (fun _ => 0) ∧ G.Loses G.cap := by
  obtain ⟨q,hq,hw,hf,hl⟩ := G.cf_boundary 0 (by omega)
  refine ⟨G.cf_wins_of_le hw (fun i hi => (hq i hi).1),?_⟩
  apply (G.cf_loses_iff_not_wins _).mpr
  intro h
  exact (G.cf_loses_iff_not_wins _).mp hl (G.cf_wins_of_le h (fun i hi => (hf i hi).2))

end RowTradeTest.Game

namespace RowTradeTest

/-- The residues of the consecutive integers starting at `k` and of length `a`. -/
def cohort (n k a : ℕ) : Finset ℕ :=
  (Finset.range a).image (fun i => (k + i) % n)

def incidence (S : Finset ℕ) (v : ℕ) : ℕ :=
  if v ∈ S then 1 else 0

theorem cohort_subset_range {n : ℕ} (hn : 0 < n) (k a : ℕ) :
    cohort n k a ⊆ Finset.range n := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_range.mpr (Nat.mod_lt (k + i) hn)

private theorem cohort_injOn {n a : ℕ} (k : ℕ) (ha : a ≤ n) :
    Set.InjOn (fun i : ℕ => (k + i) % n) (Finset.range a) := by
  intro i hi j hj hij
  have h : Nat.ModEq n i j := Nat.ModEq.add_left_cancel' k hij
  exact h.eq_of_lt_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) ha)
    (lt_of_lt_of_le (Finset.mem_range.mp hj) ha)

theorem cohort_card {n a : ℕ} (k : ℕ) (ha : a ≤ n) :
    (cohort n k a).card = a := by
  rw [cohort, Finset.card_image_of_injOn (cohort_injOn k ha), Finset.card_range]

private theorem incidence_cohort_sum {n a : ℕ} (k : ℕ) (ha : a ≤ n) (v : ℕ) :
    incidence (cohort n k a) v =
      ∑ i ∈ Finset.range a, if v = (k + i) % n then 1 else 0 := by
  calc
    incidence (cohort n k a) v =
        ∑ x ∈ cohort n k a, if v = x then 1 else 0 :=
      (Finset.sum_ite_eq (cohort n k a) v (fun _ => (1 : ℕ))).symm
    _ = _ := by rw [cohort, Finset.sum_image (cohort_injOn k ha)]

-- Each block has no repeated residues. The full prefix can wrap more than once.
private theorem incidence_three_sum {n a b c : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (hc : c ≤ n) (v : ℕ) :
    incidence (cohort n 0 a) v + incidence (cohort n a b) v +
      incidence (cohort n (a + b) c) v =
      ∑ i ∈ Finset.range (a + b + c), if v = i % n then 1 else 0 := by
  rw [incidence_cohort_sum 0 ha v, incidence_cohort_sum a hb v,
    incidence_cohort_sum (a + b) hc v, Finset.sum_range_add _ (a + b) c,
    Finset.sum_range_add _ a b]
  simp only [Nat.zero_add]

theorem cohort_balance_three {n a b c d e f : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (hc : c ≤ n) (hd : d ≤ n) (he : e ≤ n) (hf : f ≤ n)
    (htotal : a + b + c = d + e + f) (v : ℕ) :
    incidence (cohort n 0 a) v + incidence (cohort n a b) v +
      incidence (cohort n (a + b) c) v =
    incidence (cohort n 0 d) v + incidence (cohort n d e) v +
      incidence (cohort n (d + e) f) v := by
  rw [incidence_three_sum ha hb hc v, incidence_three_sum hd he hf v, htotal]

theorem cohort_balance_two {n a b d e : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (hd : d ≤ n) (he : e ≤ n) (htotal : a + b = d + e) (v : ℕ) :
    incidence (cohort n 0 a) v + incidence (cohort n a b) v =
    incidence (cohort n 0 d) v + incidence (cohort n d e) v := by
  have hzero (k : ℕ) : incidence (cohort n k 0) v = 0 := by
    simp [incidence, cohort]
  simpa only [hzero, Nat.add_zero] using
    cohort_balance_three ha hb (Nat.zero_le n) hd he (Nat.zero_le n)
      (congrArg (fun x : ℕ => x + 0) htotal) v

end RowTradeTest

/-!
# Trades by individual voter

A coalition is specified by the omitted voter labels in each type. Its
complement is the set of participants. Because the same number of
coalitions appears on the two sides, balancing omissions at each voter
is equivalent to balancing participation at that voter.
-/

namespace RowTradeTest

open Finset

abbrev Roster := ℕ → Finset ℕ

private theorem sum_incidence {n : ℕ} {s : Finset ℕ} (hs : s ⊆ range n) :
    ∑ v ∈ range n, incidence s v = s.card := by
  unfold incidence
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const_nat (fun _ _ => rfl),
    Nat.mul_one]

namespace Game

variable {r t : ℕ} (G : Game r t)

def Realizes (S : Roster) (x : Profile) : Prop :=
  ∀ i < t, S i ⊆ range (G.cap i).toNat ∧ ((S i).card : ℤ) = x i

def NamedTwo (x y a b : Profile) : Prop :=
  ∃ S T A B : Roster,
    G.Realizes S x ∧ G.Realizes T y ∧ G.Realizes A a ∧ G.Realizes B b ∧
      ∀ i < t, ∀ v < (G.cap i).toNat, incidence (S i) v + incidence (T i) v =
        incidence (A i) v + incidence (B i) v

def NamedThree (x y z a b c : Profile) : Prop :=
  ∃ S T U A B C : Roster,
    G.Realizes S x ∧ G.Realizes T y ∧ G.Realizes U z ∧
    G.Realizes A a ∧ G.Realizes B b ∧ G.Realizes C c ∧
      ∀ i < t, ∀ v < (G.cap i).toNat,
        incidence (S i) v + incidence (T i) v + incidence (U i) v =
        incidence (A i) v + incidence (B i) v + incidence (C i) v

private def segment (k : ℕ → ℕ) (x : Profile) : Roster :=
  fun i => cohort (G.cap i).toNat (k i) (x i).toNat

private theorem segment_realizes (k : ℕ → ℕ) {x : Profile} (hx : Feasible t G.cap x) :
    G.Realizes (G.segment k x) x := by
  intro i hi
  have hp := G.positive i hi
  obtain ⟨hx₀,hx₁⟩ := hx i hi
  exact ⟨cohort_subset_range (by omega) _ _, by
    unfold segment
    rw [cohort_card _ (by omega), Int.toNat_of_nonneg hx₀]⟩

theorem named_two_iff {x y a b : Profile}
    (hx : Feasible t G.cap x) (hy : Feasible t G.cap y)
    (ha : Feasible t G.cap a) (hb : Feasible t G.cap b) :
    G.NamedTwo x y a b ↔ ∀ i < t, x i + y i = a i + b i := by
  constructor
  · rintro ⟨S,T,A,B,hS,hT,hA,hB,h⟩ i hi
    have H := sum_congr (rfl : range (G.cap i).toNat = range (G.cap i).toNat)
      (fun _ hv => h i hi _ (mem_range.mp hv))
    rw [sum_add_distrib,sum_add_distrib,sum_incidence (hS i hi).1,
      sum_incidence (hT i hi).1,sum_incidence (hA i hi).1,sum_incidence (hB i hi).1] at H
    rw [← (hS i hi).2,← (hT i hi).2,← (hA i hi).2,← (hB i hi).2]
    omega
  · intro h
    refine ⟨_,_,_,_,G.segment_realizes (fun _ => 0) hx,
      G.segment_realizes (fun i => (x i).toNat) hy,
      G.segment_realizes (fun _ => 0) ha,
      G.segment_realizes (fun i => (a i).toNat) hb,?_⟩
    intro i hi v _
    have h₁ := hx i hi
    have h₂ := hy i hi
    have h₃ := ha i hi
    have h₄ := hb i hi
    have eq := h i hi
    unfold segment
    apply cohort_balance_two <;> omega

theorem named_three_iff {x y z a b c : Profile}
    (hx : Feasible t G.cap x) (hy : Feasible t G.cap y) (hz : Feasible t G.cap z)
    (ha : Feasible t G.cap a) (hb : Feasible t G.cap b) (hc : Feasible t G.cap c) :
    G.NamedThree x y z a b c ↔ ∀ i < t, x i + y i + z i = a i + b i + c i := by
  constructor
  · rintro ⟨S,T,U,A,B,C,hS,hT,hU,hA,hB,hC,h⟩ i hi
    have H := sum_congr (rfl : range (G.cap i).toNat = range (G.cap i).toNat)
      (fun _ hv => h i hi _ (mem_range.mp hv))
    simp only [sum_add_distrib,sum_incidence (hS i hi).1,sum_incidence (hT i hi).1,
      sum_incidence (hU i hi).1,sum_incidence (hA i hi).1,sum_incidence (hB i hi).1,
      sum_incidence (hC i hi).1] at H
    rw [← (hS i hi).2,← (hT i hi).2,← (hU i hi).2,
       ← (hA i hi).2,← (hB i hi).2,← (hC i hi).2]
    omega
  · intro h
    refine ⟨_,_,_,_,_,_,G.segment_realizes (fun _ => 0) hx,
      G.segment_realizes (fun i => (x i).toNat) hy,
      G.segment_realizes (fun i => (x i).toNat + (y i).toNat) hz,
      G.segment_realizes (fun _ => 0) ha,
      G.segment_realizes (fun i => (a i).toNat) hb,
      G.segment_realizes (fun i => (a i).toNat + (b i).toNat) hc,?_⟩
    intro i hi v _
    have h₁ := hx i hi
    have h₂ := hy i hi
    have h₃ := hz i hi
    have h₄ := ha i hi
    have h₅ := hb i hi
    have h₆ := hc i hi
    have eq := h i hi
    unfold segment
    apply cohort_balance_three <;> omega

def NoPair (F : Profile → Prop) : Prop :=
  ∀ a b x y : Profile, Feasible t G.cap a → Feasible t G.cap b → F a → F b →
    Feasible t G.cap x → Feasible t G.cap y → G.Loses x → G.Loses y → ¬ G.NamedTwo x y a b

def HasTriple (F : Profile → Prop) : Prop :=
  ∃ a b c x y z : Profile, Feasible t G.cap a ∧ Feasible t G.cap b ∧ Feasible t G.cap c ∧
    F a ∧ F b ∧ F c ∧ Feasible t G.cap x ∧ Feasible t G.cap y ∧ Feasible t G.cap z ∧
    G.Loses x ∧ G.Loses y ∧ G.Loses z ∧ G.NamedThree x y z a b c

theorem pair_ordinary : G.NoPair G.Wins ↔ G.Ordinary := by
  constructor
  · intro h a b x y ha hb wa wb hx hy lx ly eq
    exact h a b x y ha hb wa wb hx hy lx ly ((G.named_two_iff hx hy ha hb).mpr eq)
  · intro h a b x y ha hb wa wb hx hy lx ly e
    exact h a b x y ha hb wa wb hx hy lx ly ((G.named_two_iff hx hy ha hb).mp e)

theorem pair_invariant : G.NoPair G.CFMinimal ↔ G.Robust := by
  constructor
  · intro h p q x y hx hy lx ly e
    exact h _ _ x y (G.legal p) (G.legal q)
      ((G.cf_minimal_iff_row _).mpr ⟨p,fun _ _ => rfl⟩)
      ((G.cf_minimal_iff_row _).mpr ⟨q,fun _ _ => rfl⟩) hx hy lx ly
      ((G.named_two_iff hx hy (G.legal p) (G.legal q)).mpr e)
  · intro h a b x y ha hb ma mb hx hy lx ly e
    obtain ⟨p,hp⟩ := (G.cf_minimal_iff_row _).mp ma
    obtain ⟨q,hq⟩ := (G.cf_minimal_iff_row _).mp mb
    apply h p q x y hx hy lx ly
    intro i hi
    rw [← hp i hi,← hq i hi]
    exact (G.named_two_iff hx hy ha hb).mp e i hi

theorem triple_ordinary : G.HasTriple G.Wins ↔ G.OrdinaryThree := by
  constructor
  · rintro ⟨a,b,c,x,y,z,ha,hb,hc,wa,wb,wc,hx,hy,hz,lx,ly,lz,e⟩
    exact ⟨a,b,c,ha,hb,hc,wa,wb,wc,x,y,z,hx,hy,hz,lx,ly,lz,
      (G.named_three_iff hx hy hz ha hb hc).mp e⟩
  · rintro ⟨a,b,c,ha,hb,hc,wa,wb,wc,x,y,z,hx,hy,hz,lx,ly,lz,e⟩
    exact ⟨a,b,c,x,y,z,ha,hb,hc,wa,wb,wc,hx,hy,hz,lx,ly,lz,
      (G.named_three_iff hx hy hz ha hb hc).mpr e⟩

theorem triple_invariant : G.HasTriple G.CFMinimal ↔ G.Three := by
  constructor
  · rintro ⟨a,b,c,x,y,z,ha,hb,hc,ma,mb,mc,hx,hy,hz,lx,ly,lz,e⟩
    obtain ⟨p,hp⟩ := (G.cf_minimal_iff_row _).mp ma
    obtain ⟨q,hq⟩ := (G.cf_minimal_iff_row _).mp mb
    obtain ⟨w,hw⟩ := (G.cf_minimal_iff_row _).mp mc
    refine ⟨p,q,w,x,y,z,hx,hy,hz,lx,ly,lz,?_⟩
    intro i hi
    rw [← hp i hi,← hq i hi,← hw i hi]
    exact (G.named_three_iff hx hy hz ha hb hc).mp e i hi
  · rintro ⟨a,b,c,x,y,z,hx,hy,hz,lx,ly,lz,e⟩
    refine ⟨_,_,_,x,y,z,G.legal a,G.legal b,G.legal c,?_,?_,?_,hx,hy,hz,lx,ly,lz,?_⟩
    · exact (G.cf_minimal_iff_row _).mpr ⟨a,fun _ _ => rfl⟩
    · exact (G.cf_minimal_iff_row _).mpr ⟨b,fun _ _ => rfl⟩
    · exact (G.cf_minimal_iff_row _).mpr ⟨c,fun _ _ => rfl⟩
    · exact (G.named_three_iff hx hy hz (G.legal a) (G.legal b) (G.legal c)).mpr e

def OrdinaryGap := G.NoPair G.Wins ∧ G.HasTriple G.Wins

def InvariantGap := G.NoPair G.CFMinimal ∧ G.HasTriple G.CFMinimal

end Game

theorem ordinary_gap :
    ∃ t, 3 ≤ t ∧ t ≤ 19 ∧ (∃ G : Game 2 t, G.OrdinaryGap) ∧
      ¬ ∃ H : Game 2 (t+1), H.OrdinaryGap :=
  extension_fails (fun G => G.OrdinaryGap)
    ⟨seed.pair_ordinary.mpr seed_ordinary,
      seed.triple_ordinary.mpr (seed.three_ordinary seed_three)⟩
    (fun G h => G.ordinary_robust (G.pair_ordinary.mp h.1))

theorem invariant_gap :
    ∃ t, 3 ≤ t ∧ t ≤ 19 ∧ (∃ G : Game 2 t, G.InvariantGap) ∧
      ¬ ∃ H : Game 2 (t+1), H.InvariantGap :=
  extension_fails (fun G => G.InvariantGap)
    ⟨seed.pair_invariant.mpr (seed.ordinary_robust seed_ordinary),
      seed.triple_invariant.mpr seed_three⟩
    (fun G h => G.pair_invariant.mp h.1)

end RowTradeTest
