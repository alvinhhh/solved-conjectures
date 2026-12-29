import TradeObstruct
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

section

/-!
# A cubic bound on the number of voter types

An interior entry can account for one boundary. The remaining boundaries
are births of positive entries. To bound these, count disappearances with
the marks of a disappearing row charged only once across all other rows.
-/

namespace RowTradeTest.Game

open Finset

variable {r t : ℕ} (G : Game r t)

def interior (p : Fin r) : Finset ℕ :=
  (range t).filter (fun i => 0 < G.row p i ∧ G.row p i < G.cap i)

def dropSet (p : Fin r) : Finset ℕ :=
  (range (t-1)).filter (fun i => 0 < G.row p i ∧ G.row p (i+1) = 0)

def birthSet (p : Fin r) : Finset ℕ :=
  (range (t-1)).filter (fun i => G.row p i = 0 ∧ 0 < G.row p (i+1))

theorem interior_le (hr : G.Robust) (p : Fin r) : (G.interior p).card ≤ r+2 := by
  obtain ⟨M,hM,hcard⟩ := G.choose_marks p
  suffices (G.interior p).card ≤ M.card + 3 by omega
  apply TradeRank.interior_card_le
  intro a ha b hb c hc d hd hab hbc hcd hl hu
  simp only [interior,mem_filter,mem_range] at ha hb hc hd
  exact G.obstruct hr hM hM hab hbc hcd hd.1 ha.2.symm hb.2 hc.2 hd.2.symm hl hu

theorem drop_le (hr : G.Robust) (p : Fin r) :
    (G.dropSet p).card ≤ (r-1) * (r+1) + (r-1) := by
  classical
  let : Nonempty (Fin r) := ⟨p⟩
  choose! f hf using G.boundary
  obtain ⟨P,hP,hPc⟩ := G.choose_marks p
  let D := G.dropSet p
  let T := (univ : Finset (Fin r)).erase p
  have hD (i : ℕ) (hi : i ∈ D) :
      i+1 < t ∧ 0 < G.row p i ∧ G.row p (i+1) = 0 := by
    obtain ⟨h,m⟩ := mem_filter.mp hi
    exact ⟨by have := mem_range.mp h; omega,m⟩
  have assign (i : ℕ) (hi : i ∈ D) : f i ∈ T := by
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro hi'
    have hu := (hf i (hD i hi).1).2
    rw [hi', (hD i hi).2.2] at hu
    exact (lt_irrefl _ hu)
  have per (q : Fin r) :
      (D.filter (fun i => f i = q)).card ≤
        ((D ∩ P).filter (fun i => f i = q)).card + (r+1) := by
    obtain ⟨Q,hQ,hQc⟩ := G.choose_marks q
    let W := D.filter (fun i => f i = q)
    have hw (i : ℕ) (hi : i ∈ W) :
        i+1 < t ∧ (G.row q i < G.cap i ∧ 0 < G.row p i) ∧
        (0 < G.row q (i+1) ∧ G.row p (i+1) < G.cap (i+1)) := by
      obtain ⟨hid,hi'⟩ := mem_filter.mp hi
      obtain ⟨hlt,hpos,hz⟩ := hD i hid
      have hq := hf i hlt
      rw [hi'] at hq
      exact ⟨hlt,⟨hq.1,hpos⟩,hq.2, hz.symm ▸ G.positive (i+1) hlt⟩
    have same : W ∩ P = (D ∩ P).filter (fun i => f i = q) := by
      ext i
      simp only [W,mem_inter,mem_filter,and_right_comm]
    suffices W.card ≤ (W ∩ P).card + Q.card + 2 by
      rw [same] at this
      change W.card ≤ _
      omega
    apply TradeRank.disappearance_card_le
    · intro i hi hh
      have h1 := (hD _ (mem_filter.mp hi).1).2.2
      have h2 := (hD _ (mem_filter.mp hh).1).2.1
      omega
    · intro a ha b hb c hc hab hbc hpa hq
      exact G.obstruct hr hQ hP (Nat.lt_succ_self a) (by omega : a+1 < b+1)
        hbc (by have := (hw c hc).1; omega)
        (hw a ha).2.1 (hw a ha).2.2 (hw b hb).2.2 (hw c hc).2.1
        (fun j hj hj' hj'' => hpa ((show j = a by omega) ▸ hj)) hq
  have hsum : ∑ q ∈ T, (D.filter (fun i => f i = q)).card = D.card := by
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem assign]
  have htc : T.card = r-1 := by
    unfold T
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  calc
    D.card = _ := hsum.symm
    _ ≤ ∑ q ∈ T, (((D ∩ P).filter (fun i => f i = q)).card + (r+1)) :=
      sum_le_sum (fun q _ => per q)
    _ = ((D ∩ P).filter (fun i => f i ∈ T)).card + (r-1) * (r+1) := by
      rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter, sum_const_nat (fun _ _ => rfl), htc]
    _ ≤ _ := by
      have hsub : ((D ∩ P).filter (fun i => f i ∈ T)).card ≤ P.card :=
        card_le_card (fun _ h => (mem_inter.mp (mem_filter.mp h).1).2)
      omega

private theorem changes_le (x : Profile) (n : ℕ) (hn : ∀ i ≤ n, 0 ≤ x i) :
    ((range n).filter (fun i => x i = 0 ∧ 0 < x (i+1))).card + (if 0 < x 0 then 1 else 0)
      = ((range n).filter (fun i => 0 < x i ∧ x (i+1) = 0)).card +
        (if 0 < x n then 1 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i hi => hn i (Nat.le_succ_of_le hi))
    have hn' := hn n (Nat.le_succ n)
    have hs := hn (n+1) le_rfl
    rw [range_add_one, filter_insert, filter_insert]
    have ha : n ∉ (range n).filter (fun i => x i = 0 ∧ 0 < x (i+1)) := by simp
    have hb : n ∉ (range n).filter (fun i => 0 < x i ∧ x (i+1) = 0) := by simp
    split_ifs at * <;> (try simp only [card_insert_of_notMem ha,card_insert_of_notMem hb]) <;> omega

theorem birth_le (p : Fin r) : (G.birthSet p).card ≤ (G.dropSet p).card + 1 := by
  by_cases ht : t = 0
  · simp [birthSet,dropSet,ht]
  have hc := changes_le (G.row p) (t-1) (fun i hi => (G.legal p i (by omega)).1)
  unfold birthSet dropSet
  split_ifs at hc <;> omega

/-- The bound depends only on the number of shift-minimal winning profiles. -/
theorem type_bound (hr : G.Robust) : t ≤ r*(r+1)^2+1 := by
  classical
  let A (p : Fin r) := G.birthSet p ∪ G.interior p
  have hcover : range (t-1) ⊆ univ.biUnion A := by
    intro i hi
    have hi' := mem_range.mp hi
    obtain ⟨q,hq,hpos⟩ := G.boundary i (by omega)
    refine mem_biUnion.mpr ⟨q,mem_univ q,mem_union.mpr ?_⟩
    rcases (G.legal q i (by omega)).1.eq_or_lt with h | h
    · exact Or.inl (mem_filter.mpr ⟨hi,h.symm,hpos⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega),h,hq⟩)
  have cardA (p : Fin r) : (A p).card ≤ (r+1)^2 := by
    have he : (r-1)*(r+1)+(r-1)+1+(r+2) = (r+1)^2 := by
      have h := p.isLt
      cases r with
      | zero => omega
      | succ n => rw [Nat.succ_sub_one]; ring
    exact (card_union_le _ _).trans <| he ▸
      Nat.add_le_add ((G.birth_le p).trans (Nat.add_le_add_right (G.drop_le hr p) 1))
        (G.interior_le hr p)
  have hc : t-1 ≤ r*(r+1)^2 := calc
    t-1 = (range (t-1)).card := (card_range _).symm
    _ ≤ _ := card_le_card hcover
    _ ≤ ∑ p, (A p).card := card_biUnion_le
    _ ≤ ∑ _ : Fin r, (r+1)^2 := sum_le_sum (fun p _ => cardA p)
    _ = _ := by rw [sum_const_nat (fun _ _ => rfl),card_univ,Fintype.card_fin]
  omega

end RowTradeTest.Game

end

section

/-!
# Failure of unrestricted type extension with two shift-minimal profiles

The example has capacities (3,3,5) and participation rows (1,1,2) and
(0,1,4). All formulas below use the complementary omission counts.
-/

namespace RowTradeTest

open Finset

namespace Game

variable {r t : ℕ} (G : Game r t)

def Wins (x : Profile) : Prop :=
  ∃ q, ∀ j < t, prefixSum x j ≤ prefixSum (G.row q) j

def Ordinary : Prop :=
  ∀ a b x y : Profile,
    Feasible t G.cap a → Feasible t G.cap b → G.Wins a → G.Wins b →
    Feasible t G.cap x → Feasible t G.cap y → G.Loses x → G.Loses y →
    (∀ i < t, x i + y i = a i + b i) → False

def LosingTriple (a b c : Profile) : Prop :=
  ∃ x y z : Profile, Feasible t G.cap x ∧ Feasible t G.cap y ∧ Feasible t G.cap z ∧
    G.Loses x ∧ G.Loses y ∧ G.Loses z ∧ ∀ i < t, x i + y i + z i = a i + b i + c i

def Three : Prop :=
  ∃ u v w : Fin r, G.LosingTriple (G.row u) (G.row v) (G.row w)

def OrdinaryThree : Prop :=
  ∃ a b c : Profile, Feasible t G.cap a ∧ Feasible t G.cap b ∧ Feasible t G.cap c ∧
    G.Wins a ∧ G.Wins b ∧ G.Wins c ∧ G.LosingTriple a b c

theorem row_wins (q : Fin r) : G.Wins (G.row q) := ⟨q, fun _ _ => le_rfl⟩

theorem ordinary_robust (h : G.Ordinary) : G.Robust :=
  fun q p x y => h _ _ x y (G.legal q) (G.legal p) (G.row_wins q) (G.row_wins p)

theorem three_ordinary (h : G.Three) : G.OrdinaryThree := by
  obtain ⟨a,b,c,ht⟩ := h
  exact ⟨_,_,_,G.legal a,G.legal b,G.legal c,G.row_wins a,G.row_wins b,G.row_wins c,ht⟩

end Game

private def triple (x y z : ℤ) : Profile
  | 0 => x
  | 1 => y
  | _ => z

private theorem indices (i : ℕ) (h : i < 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

def seed : Game 2 3 where
  cap := triple 3 3 5
  row q := if q = 0 then triple 2 2 3 else triple 3 2 1
  positive := by
    intro i hi
    rcases indices i hi with rfl | rfl | rfl <;> decide
  legal := by
    intro q i hi
    fin_cases q <;> rcases indices i hi with rfl | rfl | rfl <;> decide
  antichain := by
    intro p q h
    fin_cases p <;> fin_cases q
    · exact (h rfl).elim
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact (h rfl).elim
  boundary := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> exact ⟨0, by decide⟩

private theorem low (x : Profile) (hx : seed.Loses x) :
    (2 < x 0 ∨ 4 < x 0 + x 1 ∨ 7 < x 0 + x 1 + x 2) ∧
    (3 < x 0 ∨ 5 < x 0 + x 1 ∨ 6 < x 0 + x 1 + x 2) := by
  constructor
  · obtain ⟨i,h,e⟩ := hx 0
    rcases indices i h with rfl | rfl | rfl
    · exact Or.inl (by simpa [prefixSum,range_add_one,seed,triple] using e)
    · exact Or.inr (Or.inl (by simpa [prefixSum,sum_range_succ,seed,triple] using e))
    · exact Or.inr (Or.inr (by simpa [prefixSum,sum_range_succ,seed,triple] using e))
  · obtain ⟨i,h,e⟩ := hx 1
    rcases indices i h with rfl | rfl | rfl
    · exact Or.inl (by simpa [prefixSum,range_add_one,seed,triple] using e)
    · exact Or.inr (Or.inl (by simpa [prefixSum,sum_range_succ,seed,triple] using e))
    · exact Or.inr (Or.inr (by simpa [prefixSum,sum_range_succ,seed,triple] using e))

private theorem high (x : Profile) (hx : seed.Wins x) :
    (x 0 ≤ 2 ∧ x 0 + x 1 ≤ 4 ∧ x 0 + x 1 + x 2 ≤ 7) ∨
    (x 0 ≤ 3 ∧ x 0 + x 1 ≤ 5 ∧ x 0 + x 1 + x 2 ≤ 6) := by
  obtain ⟨q,hq⟩ := hx
  have h₀ := hq 0 (by decide)
  have h₁ := hq 1 (by decide)
  have h₂ := hq 2 (by decide)
  fin_cases q
  · left
    simpa [prefixSum,sum_range_succ,seed,triple] using And.intro h₀ (And.intro h₁ h₂)
  · right
    simpa [prefixSum,sum_range_succ,seed,triple] using And.intro h₀ (And.intro h₁ h₂)

private theorem limits (x : Profile) (hx : Feasible 3 seed.cap x) :
    (0 ≤ x 0 ∧ x 0 ≤ 3) ∧ (0 ≤ x 1 ∧ x 1 ≤ 3) ∧ 0 ≤ x 2 ∧ x 2 ≤ 5 :=
  ⟨hx 0 (by decide),hx 1 (by decide),hx 2 (by decide)⟩

/-- The only ambiguous omission score is 27. A tied winning coalition omits
two first-type voters, whereas a tied losing one omits zero or three. -/
private def score (x : Profile) := 5*x 0 + 4*x 1 + 3*x 2

private theorem win_score (x : Profile) (h : seed.Wins x) :
    score x ≤ 27 ∧ (score x = 27 → x 0 = 2) := by
  have := high x h
  unfold score
  omega

private theorem lose_score (x : Profile) (f : Feasible 3 seed.cap x) (h : seed.Loses x) :
    27 ≤ score x ∧ (score x = 27 → x 0 = 0 ∨ x 0 = 3) := by
  have hl := low x h
  have hf := limits x f
  unfold score
  omega

theorem seed_ordinary : seed.Ordinary := by
  intro a b x y _ _ ha hb fx fy hx hy h
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have ha' := win_score a ha
  have hb' := win_score b hb
  have hx' := lose_score x fx hx
  have hy' := lose_score y fy hy
  have he : score x + score y = score a + score b := by unfold score; omega
  omega

theorem seed_three : seed.Three := by
  refine ⟨0,0,0,triple 0 3 5,triple 3 0 4,triple 3 3 0,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rcases indices i hi with rfl | rfl | rfl <;> decide
  · intro i hi
    rcases indices i hi with rfl | rfl | rfl <;> decide
  · intro i hi
    rcases indices i hi with rfl | rfl | rfl <;> decide
  · intro q
    fin_cases q <;> exact ⟨2,by decide,by decide⟩
  · intro q
    fin_cases q
    · exact ⟨0,by decide,by decide⟩
    · exact ⟨2,by decide,by decide⟩
  · intro q
    fin_cases q <;> exact ⟨1,by decide,by decide⟩
  · intro i hi
    rcases indices i hi with rfl | rfl | rfl <;> decide

/-- No predicate entailing invariant two-robustness and containing the seed
can always be preserved by adding one type and keeping two rows. -/
theorem extension_fails (P : ∀ {t}, Game 2 t → Prop) (hs : P seed)
    (hr : ∀ {t} (G : Game 2 t), P G → G.Robust) :
    ∃ t, 3 ≤ t ∧ t ≤ 19 ∧ (∃ G : Game 2 t, P G) ∧ ¬ ∃ H : Game 2 (t+1), P H := by
  by_contra hn
  have step (t : ℕ) (ht : 3 ≤ t) (G : Game 2 t) (hg : P G) :
      ∃ H : Game 2 (t+1), P H := by
    by_contra hh
    have hgt := G.type_bound (hr G hg)
    exact hn ⟨t,ht,by omega,⟨G,hg⟩,hh⟩
  have all (n : ℕ) : ∃ G : Game 2 (3+n), P G := by
    induction n with
    | zero => exact ⟨seed,hs⟩
    | succ n ih =>
      obtain ⟨G,hg⟩ := ih
      exact step (3+n) (by omega) G hg
  obtain ⟨G,hg⟩ := all 17
  have := G.type_bound (hr G hg)
  omega

theorem invariant_extension_fails :
    ∃ t, 3 ≤ t ∧ t ≤ 19 ∧ (∃ G : Game 2 t, G.Robust ∧ G.Three) ∧
      ¬ ∃ H : Game 2 (t+1), H.Robust ∧ H.Three :=
  extension_fails (fun G => G.Robust ∧ G.Three)
    ⟨seed.ordinary_robust seed_ordinary, seed_three⟩ (fun _ h => h.1)

theorem ordinary_extension_fails :
    ∃ t, 3 ≤ t ∧ t ≤ 19 ∧ (∃ G : Game 2 t, G.Ordinary ∧ G.OrdinaryThree) ∧
      ¬ ∃ H : Game 2 (t+1), H.Ordinary ∧ H.OrdinaryThree :=
  extension_fails (fun G => G.Ordinary ∧ G.OrdinaryThree)
    ⟨seed_ordinary, seed.three_ordinary seed_three⟩ (fun G h => G.ordinary_robust h.1)

end RowTradeTest

end
