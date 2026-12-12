import SpiderArmsInterface
import SpiderCount
import SpiderFort
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Fintype.Sets
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum

/-!
# Connected forcing sets containing the stem

The arm count in §1 of the Wang spider threshold proof, for an arbitrary
connected stem. The labels distinguish arms even when their lengths agree.
-/

namespace Spider

open SimpleGraph Set
open scoped Classical

/-- If a connected induced subgraph crosses a cut with a single possible
outside endpoint, it contains that endpoint. -/
theorem BoundaryAt.mem_of_connected {V : Type*} {H : SimpleGraph V} {v : V}
    {U B : Set V} (cut : BoundaryAt H v U) (hc : (H.induce B).Connected)
    {x y : V} (hx : x ∈ B) (hxu : x ∉ U) (hy : y ∈ B) (hyu : y ∈ U) : v ∈ B := by
  by_contra hv
  have closed : ∀ z : B, (H.induce B).Reachable ⟨x, hx⟩ z → z.val ∉ U := by
    intro z hz
    rw [reachable_iff_reflTransGen] at hz
    induction hz with
    | refl => exact hxu
    | @tail u w _ edge ih =>
      intro hw
      have e : u.val = v := cut ih hw edge
      exact hv (e ▸ u.property)
  exact closed ⟨y, hy⟩ (hc _ _) hyu

variable {S : Type} {A : S → Type} {d : ∀ s, A s → ℕ}
  {H : SimpleGraph S} {B : Set (ArmVertex d)}

/-- Positions from index k onwards on a single arm. -/
def armTail (d : ∀ s, A s → ℕ) (s : S) (a : A s) (k : ℕ) : Set (ArmVertex d) :=
  {v | ∃ i : Fin (d s a), k ≤ i.val ∧ v = armV d s a i}

theorem boundaryAt_arm (s : S) (a : A s) :
    BoundaryAt (armGraph d H) (stemV d s) (armTail d s a 0) := by
  rintro x _ hx ⟨i, _, rfl⟩ e
  change ArmAdj d H x (armV d s a i) at e
  cases e with
  | attach => rfl
  | step => exact (hx ⟨_, Nat.zero_le _, rfl⟩).elim

theorem boundaryAt_armTail (s : S) (a : A s) (i : Fin (d s a)) :
    BoundaryAt (armGraph d H) (armV d s a i) (armTail d s a (i.val + 1)) := by
  rintro x _ hx ⟨j, hj, rfl⟩ e
  change ArmAdj d H x (armV d s a j) at e
  cases e with
  | attach h => omega
  | @step _ _ k _ h =>
    have hk : ¬ i.val + 1 ≤ k.val := fun hle => hx ⟨k, hle, rfl⟩
    exact congrArg (armV d s a) (Fin.ext (by omega))

theorem disjoint_arms {s : S} {a b : A s} (hne : a ≠ b) :
    Disjoint (armTail d s a 0) (armTail d s b 0) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i, _, rfl⟩ ⟨j, _, he⟩
  cases he
  exact hne rfl

/-- A connected set reaching an arm from its stem must contain each earlier position. -/
theorem mem_earlier (hc : ((armGraph d H).induce B).Connected)
    (hs : ContainsStem d B) {s : S} {a : A s} {i j : Fin (d s a)}
    (hj : armV d s a j ∈ B) (hlt : i.val < j.val) : armV d s a i ∈ B := by
  refine (boundaryAt_armTail s a i).mem_of_connected hc (hs s) ?_ hj ⟨j, hlt, rfl⟩
  rintro ⟨k, _, he⟩
  cases he

/-- The first omitted position, or the arm length if no position is omitted. -/
theorem exists_prefix_length (hc : ((armGraph d H).induce B).Connected)
    (hs : ContainsStem d B) (s : S) (a : A s) :
    ∃ k : Fin (d s a + 1), ∀ i, armV d s a i ∈ B ↔ i.val < k.val := by
  let miss := fun n : ℕ => ∀ h : n < d s a, armV d s a ⟨n, h⟩ ∉ B
  have last : miss (d s a) := fun h => (Nat.lt_irrefl _ h).elim
  have ex : ∃ n, miss n := ⟨_, last⟩
  refine ⟨⟨Nat.find ex, Nat.lt_succ_of_le (Nat.find_min' ex last)⟩, fun i => ?_⟩
  change armV d s a i ∈ B ↔ i.val < Nat.find ex
  constructor
  · intro hi
    by_contra! hle
    rcases hle.eq_or_lt with he | hlt
    · have hm : miss i.val := he ▸ Nat.find_spec ex
      exact hm i.isLt hi
    · exact Nat.find_spec ex (hlt.trans i.isLt) (mem_earlier hc hs hi hlt)
  · intro hlt
    by_contra hi
    exact Nat.find_min ex hlt (fun _ => hi)

/-- The initial vertex set encoded by the given labelled prefix lengths. -/
def prefixSet (d : ∀ s, A s → ℕ) (c : Choices d) : Set (ArmVertex d) :=
  fun v => match v with
  | .inl _ => True
  | .inr ⟨s, a, i⟩ => i.val < (c.val s a).val

theorem containsStem_prefixSet (c : Choices d) : ContainsStem d (prefixSet d c) :=
  fun _ => trivial

@[simp] theorem arm_mem_prefixSet (c : Choices d) (s : S) (a : A s) (i : Fin (d s a)) :
    armV d s a i ∈ prefixSet d c ↔ i.val < (c.val s a).val := Iff.rfl

theorem prefixSet_injective (d : ∀ s, A s → ℕ) : Function.Injective (prefixSet d) := by
  intro c f he
  have le : ∀ u v : Choices d, prefixSet d u = prefixSet d v →
      ∀ s a, (u.val s a).val ≤ (v.val s a).val := by
    intro u v h s a
    by_contra! hlt
    let i : Fin (d s a) := ⟨(v.val s a).val, by omega⟩
    have hi : armV d s a i ∈ prefixSet d u := hlt
    rw [h] at hi
    exact Nat.lt_irrefl _ ((arm_mem_prefixSet v s a i).mp hi)
  exact Subtype.ext (funext fun s => funext fun a =>
    Fin.ext (le_antisymm (le c f he s a) (le f c he.symm s a)))

/-- Two missing arms at a common stem would obstruct all forces into their union. -/
theorem exists_choice_of_good (hd : ∀ s a, 0 < d s a) (hs : ContainsStem d B)
    (hg : Good (armGraph d H) B) : ∃ c : Choices d, prefixSet d c = B := by
  let f := fun s a => Classical.choose (exists_prefix_length hg.connected hs s a)
  have spec : ∀ s a i, armV d s a i ∈ B ↔ i.val < (f s a).val :=
    fun s a => Classical.choose_spec (exists_prefix_length hg.connected hs s a)
  have valid : ∀ s a b, f s a = 0 → f s b = 0 → a = b := by
    intro s a b ha hb
    by_contra hne
    have hn : ∀ a : A s, (armTail d s a 0).Nonempty :=
      fun a => ⟨_, ⟨0, hd s a⟩, le_rfl, rfl⟩
    have empty : ∀ a : A s, f s a = 0 → ¬ (armTail d s a 0 ∩ B).Nonempty := by
      rintro a hz ⟨_, ⟨i, _, rfl⟩, hi⟩
      have hlt := (spec s a i).mp hi
      rw [hz] at hlt
      exact Nat.not_lt_zero _ hlt
    exact (hg.successful.hits_one (boundaryAt_arm s a) (boundaryAt_arm s b)
      (hn a) (hn b) (disjoint_arms hne)).elim (empty a ha) (empty b hb)
  refine ⟨⟨f, valid⟩, Set.ext ?_⟩
  rintro (s | ⟨s, a, i⟩)
  · exact iff_of_true trivial (hs s)
  · exact (spec s a i).symm

/-- The stem paths and the paths along the chosen prefixes all lie in the induced graph. -/
theorem connected_prefixSet (hc : H.Connected) (c : Choices d) :
    ((armGraph d H).induce (prefixSet d c)).Connected := by
  let K := (armGraph d H).induce (prefixSet d c)
  let inc : H →g K := {
    toFun := fun s => ⟨stemV d s, containsStem_prefixSet c s⟩
    map_rel' := fun e => ArmAdj.stem e }
  obtain ⟨r⟩ := hc.nonempty
  refine (connected_iff_exists_forall_reachable K).mpr ⟨inc r, ?_⟩
  rintro ⟨s | ⟨s, a, ⟨n, hn⟩⟩, h⟩
  · exact (hc r s).map inc
  · apply ((hc r s).map inc).trans
    change n < (c.val s a).val at h
    induction n with
    | zero => exact Adj.reachable (show K.Adj (inc s) _ from ArmAdj.attach rfl)
    | succ n ih =>
      have hn' : n < d s a := by omega
      have h' : n < (c.val s a).val := by omega
      exact (ih hn' h').trans (Adj.reachable (show K.Adj _ _ from ArmAdj.step (.inl rfl)))

/-- Any nonempty subset of the white vertices has an entry. Choose its
nearest position on any arm it meets. An interior position has its
predecessor as witness. At position zero use the stem vertex instead. -/
theorem successful_prefixSet [Finite S] [∀ s, Finite (A s)] (H : SimpleGraph S)
    (c : Choices d) : Successful (armGraph d H) (prefixSet d c) := by
  apply successful_iff.mpr
  intro W hne hd
  have outside : ∀ s, stemV d s ∉ W :=
    fun s hw => Set.disjoint_left.mp hd hw (containsStem_prefixSet c s)
  have missing : ∀ s a i, armV d s a i ∈ W → i.val = 0 → c.val s a = 0 := by
    intro s a i hw hi
    have h : ¬ i.val < (c.val s a).val := Set.disjoint_left.mp hd hw
    exact Fin.ext (show (c.val s a).val = 0 by omega)
  obtain ⟨s | ⟨s, a, j⟩, hw⟩ := hne
  · exact (outside s hw).elim
  let U : Set (Fin (d s a)) := {i | armV d s a i ∈ W}
  obtain ⟨i, hi, least⟩ := Set.exists_min_image U Fin.val U.toFinite ⟨j, hw⟩
  by_cases hz : i.val = 0
  · refine ⟨stemV d s, outside s, armV d s a i, ⟨hi, ArmAdj.attach hz⟩, ?_⟩
    rintro z ⟨hwz, e⟩
    change ArmAdj d H (stemV d s) z at e
    cases e with
    | @stem _ t _ => exact (outside t hwz).elim
    | @attach _ b k hk =>
      have he := c.property s a b (missing s a i hi hz) (missing s b k hwz hk)
      subst b
      exact congrArg (armV d s a) (Fin.ext (hk.trans hz.symm))
  · let p : Fin (d s a) := ⟨i.val - 1, by omega⟩
    have hp : p.val + 1 = i.val := by dsimp [p]; omega
    have hpw : armV d s a p ∉ W := fun h => (by have := least p h; omega)
    refine ⟨armV d s a p, hpw, armV d s a i, ⟨hi, ArmAdj.step (.inl hp)⟩, ?_⟩
    rintro z ⟨hwz, e⟩
    change ArmAdj d H (armV d s a p) z at e
    cases e with
    | detach => exact (outside s hwz).elim
    | @step _ _ _ k hk =>
      have := least k hwz
      exact congrArg (armV d s a) (Fin.ext (by omega))

/-- The objects being counted are subsets of the original vertex type. -/
abbrev StemGoodSets (d : ∀ s, A s → ℕ) (H : SimpleGraph S) :=
  {B : Set (ArmVertex d) // ContainsStem d B ∧ Good (armGraph d H) B}

section Equivalence
variable [Finite S] [∀ s, Finite (A s)]

theorem good_prefixSet (hc : H.Connected) (c : Choices d) :
    Good (armGraph d H) (prefixSet d c) :=
  ⟨connected_prefixSet hc c, successful_prefixSet H c⟩

/-- For an initial set containing the stem, connected forcing is equivalent
to having a unique admissible system of prefix lengths. -/
theorem good_iff_existsUnique_choice (hc : H.Connected) (hd : ∀ s a, 0 < d s a)
    (hs : ContainsStem d B) :
    Good (armGraph d H) B ↔ ∃! c : Choices d, prefixSet d c = B := by
  constructor
  · intro hg
    obtain ⟨c, he⟩ := exists_choice_of_good hd hs hg
    exact ⟨c, he, fun f hf => prefixSet_injective d (hf.trans he.symm)⟩
  · rintro ⟨c, rfl, _⟩
    exact good_prefixSet hc c

variable (d H)

/-- Decode a connected forcing set containing the stem. The inverse takes
exactly the specified initial prefix on each labelled arm. -/
noncomputable def stemGoodEquivChoices (hc : H.Connected) (hd : ∀ s a, 0 < d s a) :
    StemGoodSets d H ≃ Choices d where
  toFun B := Classical.choose (exists_choice_of_good hd B.property.1 B.property.2)
  invFun c := ⟨prefixSet d c, containsStem_prefixSet c, good_prefixSet hc c⟩
  left_inv B := Subtype.ext (Classical.choose_spec
    (exists_choice_of_good hd B.property.1 B.property.2))
  right_inv c := prefixSet_injective d (Classical.choose_spec
    (exists_choice_of_good hd (containsStem_prefixSet c) (good_prefixSet hc c)))

@[simp] theorem stemGoodEquivChoices_symm_apply (hc : H.Connected)
    (hd : ∀ s a, 0 < d s a) (c : Choices d) :
    ((stemGoodEquivChoices d H hc hd).symm c).val = prefixSet d c := rfl

end Equivalence

section Counting
variable [Fintype S] [∀ s, Fintype (A s)] (d H)

/-- The count includes empty groups at stem vertices with no attached arms. -/
theorem card_stemGoodSets (hc : H.Connected) (hd : ∀ s a, 0 < d s a) :
    (Fintype.card (StemGoodSets d H) : ℚ) = C (G d) := by
  rw [Fintype.card_congr (stemGoodEquivChoices d H hc hd), card_choices d hd]

/-- The product formula of §1, with one factor per stem vertex. -/
theorem card_stemGoodSets_product (hc : H.Connected) (hd : ∀ s a, 0 < d s a) :
    (Fintype.card (StemGoodSets d H) : ℚ) =
      ∏ s, (∏ a, (d s a : ℚ)) * (1 + ∑ a, (d s a : ℚ)⁻¹) := by
  rw [card_stemGoodSets d H hc hd, C_G]
  exact Finset.prod_congr rfl fun s _ => F_lengths (d s)

end Counting

#print axioms armGraph
#print axioms exists_choice_of_good
#print axioms prefixSet_injective
#print axioms connected_prefixSet
#print axioms successful_prefixSet
#print axioms good_iff_existsUnique_choice
#print axioms stemGoodEquivChoices
#print axioms card_stemGoodSets
#print axioms card_stemGoodSets_product

end Spider
