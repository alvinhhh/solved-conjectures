import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Finset.Max

noncomputable section

namespace InsertionPF

private theorem dyadic_agent_load_range (n : ℕ) {b : ℝ} (hb : 0 < b) (h : ℝ) :
    (∑ i ∈ Finset.range n, h / (4 * b * 2 ^ i)) =
      h / (2 * b) - h / (2 * b * 2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    field_simp
    ring

/-- An agent in at most one support per dyadic level receives a total charge of at most one. -/
theorem dyadic_agent_load_le_one {V : Type*} (s : Finset V) (e : V → ℕ)
    (he : Set.InjOn e ↑s) {b h : ℝ} (hb : 0 < b) (hh : 0 ≤ h) (hcap : h ≤ 2 * b) :
    ∑ v ∈ s, h / (4 * b * 2 ^ e v) ≤ 1 := by
  let n := (s.image e).sup id + 1
  have hs : s.image e ⊆ Finset.range n := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  calc
    _ = ∑ i ∈ s.image e, h / (4 * b * 2 ^ i) := (Finset.sum_image he).symm
    _ ≤ ∑ i ∈ Finset.range n, h / (4 * b * 2 ^ i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ = h / (2 * b) - h / (2 * b * 2 ^ n) := dyadic_agent_load_range n hb h
    _ ≤ h / (2 * b) := sub_le_self _ (by positivity)
    _ ≤ 1 := (div_le_one (by positivity : 0 < 2 * b)).mpr hcap

#print axioms dyadic_agent_load_le_one

end InsertionPF

end

noncomputable section
namespace InsertionPF

variable {Vertex Person : Type*}

/-- The original vertices missed on both sides of an arc cover form an
independent set large enough to account for every path. -/
theorem arcCover_independent_set
    (V L R : Finset Vertex) (arc : Vertex → Vertex → Prop) (paths : ℕ)
    (hcover : ∀ u ∈ V, ∀ v ∈ V, arc u v → u ∈ L ∨ v ∈ R)
    (hcount : paths + L.card + R.card ≤ V.card) :
    ∃ S ⊆ V, paths ≤ S.card ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ arc u v := by
  classical
  refine ⟨V \ (L ∪ R), Finset.sdiff_subset, ?_, ?_⟩
  · have hsplit := Finset.card_sdiff_add_card_inter V (L ∪ R)
    have hsize : (V ∩ (L ∪ R)).card ≤ L.card + R.card :=
      (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_union_le L R)
    omega
  · intro u hu v hv huv
    obtain ⟨huV, hu'⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hvV, hv'⟩ := Finset.mem_sdiff.mp hv
    rcases hcover u huV v hvV huv with hL | hR
    · exact hu' (Finset.mem_union.mpr (Or.inl hL))
    · exact hv' (Finset.mem_union.mpr (Or.inr hR))

#print axioms arcCover_independent_set

/-- Counting the same charges by vertex and by person bounds the total demand.
Only the aggregate lower and upper bounds are needed. -/
theorem charge_card_mul_le_population
    (S : Finset Vertex) (population : Finset Person) (h : ℕ)
    (charge : Vertex → Person → ℝ)
    (hdemand : ∀ v ∈ S, (h : ℝ) ≤ ∑ i ∈ population, charge v i)
    (hcapacity : ∀ i ∈ population, ∑ v ∈ S, charge v i ≤ 1) :
    S.card * h ≤ population.card := by
  have hreal : (S.card : ℝ) * h ≤ population.card := by
    calc
      (S.card : ℝ) * h = ∑ _v ∈ S, (h : ℝ) := by simp
      _ ≤ ∑ v ∈ S, ∑ i ∈ population, charge v i := Finset.sum_le_sum hdemand
      _ = ∑ i ∈ population, ∑ v ∈ S, charge v i := Finset.sum_comm
      _ ≤ ∑ _i ∈ population, (1 : ℝ) := Finset.sum_le_sum hcapacity
      _ = population.card := by simp
  exact_mod_cast hreal

#print axioms charge_card_mul_le_population

/-- An arc cover with at most the matching size certifies the path budget
when independent vertices together charge each person at most one. -/
theorem insertion_path_budget
    (V L R : Finset Vertex) (arc : Vertex → Vertex → Prop)
    (population : Finset Person) (charge : Vertex → Person → ℝ)
    (paths h n k : ℕ) (hh : 0 < h)
    (hpopulation : population.card ≤ n) (hbudget : n ≤ k * h)
    (hcover : ∀ u ∈ V, ∀ v ∈ V, arc u v → u ∈ L ∨ v ∈ R)
    (hcount : paths + L.card + R.card ≤ V.card)
    (hdemand : ∀ v ∈ V, (h : ℝ) ≤ ∑ i ∈ population, charge v i)
    (hcapacity : ∀ S ⊆ V, (∀ u ∈ S, ∀ v ∈ S, ¬ arc u v) →
      ∀ i ∈ population, ∑ v ∈ S, charge v i ≤ 1) :
    paths ≤ k := by
  obtain ⟨S, hSV, hpaths, hind⟩ := arcCover_independent_set V L R arc paths hcover hcount
  have hsize := charge_card_mul_le_population S population h charge
    (fun v hv => hdemand v (hSV hv)) (hcapacity S hSV hind)
  exact hpaths.trans (Nat.le_of_mul_le_mul_right
    (hsize.trans (hpopulation.trans hbudget)) hh)

#print axioms insertion_path_budget

end InsertionPF
end

noncomputable section
namespace InsertionPF

variable {X : Type*} [PseudoMetricSpace X]

/-- Even the longest allowed arc transmits service with a factor of six. -/
theorem serviceAlongArc {p u v : X} {r s : ℝ}
    (hp : dist p u ≤ 8 * r) (hscale : 8 * r ≤ s) (harc : dist u v ≤ 5 * s) :
    dist p v ≤ 6 * s := by
  linarith only [dist_triangle p u v, hp, hscale, harc]

/-- Removing B from A → B → C permits the shortcut to a surviving C.
The first two conclusions retain the sharper estimates at the old scale. -/
theorem bypassMiddleVertex {a b c : X} {r s t t' : ℝ}
    (hab : 8 * r ≤ s) (hbc : 8 * s ≤ t)
    (dab : dist a b ≤ 4 * s) (dbc : dist b c ≤ 3 * t) (hgrow : t ≤ t') :
    64 * r ≤ t ∧ dist a c ≤ 7 / 2 * t ∧
    8 * r ≤ t' ∧ dist a c ≤ 5 * t' := by
  have ht : 0 ≤ t := by linarith only [dbc, dist_nonneg (x := b) (y := c)]
  have hgap : 64 * r ≤ t := by linarith only [hab, hbc]
  have hshort : dist a c ≤ 7 / 2 * t := by
    linarith only [dist_triangle a b c, dab, dbc, hbc]
  exact ⟨hgap, hshort, by linarith only [hgap, ht, hgrow],
    by linarith only [hshort, ht, hgrow]⟩

/-- A surviving terminal vertex keeps its incoming arc and service as it grows.
The multiplier is three for B → C and five for A → C. -/
theorem terminalGrowth {p u c : X} {r s t m : ℝ}
    (hm : 0 ≤ m) (hgrow : s ≤ t) (hgap : 8 * r ≤ s)
    (harc : dist u c ≤ m * s) (hp : dist p c ≤ 7 * s) :
    8 * r ≤ t ∧ dist u c ≤ m * t ∧ dist p c ≤ 7 * t := by
  exact ⟨hgap.trans hgrow, harc.trans (mul_le_mul_of_nonneg_left hgrow hm),
    by linarith only [hp, hgrow]⟩

/-- On doubling, the old B becomes A and its old C neighbor supplies a new B
at w. The scale stays fixed while the endpoint moves by at most one scale. -/
theorem epochArcToNewB {u x w : X} {r s : ℝ}
    (hgap : 8 * r ≤ s) (harc : dist u x ≤ 3 * s) (hmove : dist w x ≤ s) :
    8 * r ≤ s ∧ dist u w ≤ 4 * s := by
  rw [dist_comm w x] at hmove
  exact ⟨hgap, by linarith only [dist_triangle u x w, harc, hmove]⟩

/-- When only C remains, the old B → C arc becomes A → C. -/
theorem epochArcToRemainingC {u x : X} {r s t : ℝ}
    (hgap : 8 * r ≤ s) (harc : dist u x ≤ 3 * s) (hgrow : s ≤ t) :
    8 * r ≤ t ∧ dist u x ≤ 5 * t := by
  exact ⟨hgap.trans hgrow, by
    linarith only [harc, hgrow, dist_nonneg (x := u) (y := x)]⟩

/-- A C vertex can supply either or both new starts using the same open site. -/
theorem epochServiceFromC {p x w : X} {s t : ℝ}
    (hp : dist p x ≤ 7 * s) :
    (dist w x ≤ s → dist p w ≤ 8 * s) ∧ (s ≤ t → dist p x ≤ 7 * t) := by
  constructor
  · intro hmove
    rw [dist_comm w x] at hmove
    linarith only [dist_triangle p x w, hp, hmove]
  · intro hgrow
    linarith only [hp, hgrow]

/-- B and C from one birth form an arc whenever B escaped suppression,
both on insertion and when a C group splits at an epoch boundary. -/
theorem sameBirthArcBC {w x : X} {s t : ℝ}
    (hbirth : dist w x ≤ s) (hlive : ¬ (t ≤ 8 * s ∧ dist w x ≤ 20 * s)) :
    8 * s < t ∧ dist w x ≤ 3 * t := by
  have hs : 0 ≤ s := dist_nonneg.trans hbirth
  have hgap : 8 * s < t := lt_of_not_ge fun h =>
    hlive ⟨h, by linarith only [hbirth, hs]⟩
  exact ⟨hgap, by linarith only [hs, hbirth, hgap]⟩

/-- Any surviving listed demand, including a transferred one, forces the gap
between a fresh A and either fresh higher vertex at the same birth. -/
theorem freshArcFromA {a x v y : X} {r t R : ℝ}
    (ha : dist a x ≤ r) (hv : dist v x ≤ t)
    (hr : r ≤ 2 * R) (hy : dist y a ≤ 20 * R)
    (hlive : ¬ (t ≤ 400 * R ∧ dist y v ≤ 400 * R)) :
    8 * r < t ∧ dist a v ≤ 4 * t := by
  have hr0 : 0 ≤ r := dist_nonneg.trans ha
  rw [dist_comm v x] at hv
  have hav : dist a v ≤ r + t := (dist_triangle a x v).trans (add_le_add ha hv)
  have hgap : 8 * r < t := by
    apply lt_of_not_ge
    intro ht
    have hnear : dist y v ≤ 38 * R := by
      linarith only [dist_triangle y a v, hy, hav, ht, hr]
    exact hlive ⟨by linarith only [ht, hr, hr0], by linarith only [hnear, hr, hr0]⟩
  exact ⟨hgap, by linarith only [hav, hgap, hr0]⟩

/-- Compare the nearest feasible site p with the feasible witness w.
A and B are located at w, while C is located at the arriving point x. -/
theorem freshSiteService {p w x : X} {s : ℝ}
    (hclosest : dist p x ≤ dist w x) (hw : dist w x ≤ s) :
    dist p x ≤ s ∧ dist p w ≤ 2 * s := by
  have hpx := hclosest.trans hw
  rw [dist_comm w x] at hw
  exact ⟨hpx, by linarith only [dist_triangle p x w, hpx, hw]⟩

#print axioms serviceAlongArc
#print axioms bypassMiddleVertex
#print axioms terminalGrowth
#print axioms epochArcToNewB
#print axioms epochArcToRemainingC
#print axioms epochServiceFromC
#print axioms sameBirthArcBC
#print axioms freshArcFromA
#print axioms freshSiteService

end InsertionPF
end

noncomputable section

namespace InsertionPF

variable {X : Type*} [PseudoMetricSpace X]

/-- A finite sequence of replacements. The inequality also allows exact halving. -/
inductive ReplacementPath (x : X) (s : ℝ) : X → ℝ → Prop where
  | start (hs : 0 ≤ s) : ReplacementPath x s x s
  | step {a b : X} {u v : ℝ} (prev : ReplacementPath x s a u)
      (hv : 0 ≤ v) (half : 2 * v ≤ u) (move : dist a b ≤ u + v) :
      ReplacementPath x s b v

/-- The unused allowance at the last site is three times its radius. -/
theorem replacementPath_bound {x y : X} {s t : ℝ} (path : ReplacementPath x s y t) :
    0 ≤ t ∧ t ≤ s ∧ dist x y + 3 * t ≤ 3 * s := by
  induction path with
  | start hs => exact ⟨hs, le_rfl, by simp⟩
  | @step a b u v _ hv half move ih =>
    refine ⟨hv, by linarith [ih.2.1], ?_⟩
    linarith only [ih.2.2, dist_triangle x a b, move, half]

/-- For a selected insertion use the insertion ball itself as the blocker.
For a blocked insertion, p is the shared support point. -/
theorem insertion_net_bound {y x w p a b : X} {R r s t : ℝ}
    (arrival : dist y x ≤ R) (inside : dist x w ≤ r) (small : r ≤ R)
    (shared : dist w p ≤ r) (overlap : dist p a ≤ s) (blocker : s ≤ 2 * r)
    (path : ReplacementPath a s b t) :
    t ≤ 2 * R ∧ dist y b ≤ 12 * R := by
  obtain ⟨ht, hts, hmove⟩ := replacementPath_bound path
  refine ⟨by linarith, ?_⟩
  linarith [dist_nonneg (x := y) (y := x), dist_triangle y x w,
    dist_triangle y w p, dist_triangle y p a, dist_triangle y a b]

/-- A demand transferred between bases in the same epoch. -/
theorem transferred_base_bound {y a b : X} {R s t : ℝ}
    (initial : dist y a ≤ 12 * R) (small : s ≤ 2 * R)
    (path : ReplacementPath a s b t) :
    t ≤ 2 * R ∧ dist y b ≤ 20 * R := by
  obtain ⟨ht, hts, hmove⟩ := replacementPath_bound path
  exact ⟨by linarith, by linarith [dist_triangle y a b]⟩

/-- Physical coverage invariant for one vertex. -/
def VertexServed (C : Set X) (z : X) (s : ℝ) : Prop :=
  ∃ c ∈ C, dist z c ≤ 8 * s

/-- A currently live member of a group at its birth point. -/
def BirthMember (C : Set X) (a : X) (u : ℝ) : Prop :=
  ∃ (x : X) (t : ℝ), dist a x ≤ u ∧ t ≤ u ∧ VertexServed C x t

theorem birthMember_bound {C : Set X} {a : X} {u : ℝ} (h : BirthMember C a u) :
    ∃ c ∈ C, dist a c ≤ 9 * u := by
  obtain ⟨x, t, hax, htu, c, hc, hxc⟩ := h
  exact ⟨c, hc, by linarith [dist_triangle a x c]⟩

/-- The current record is a C member, an unsuppressed B, or a suppressed B
whose original suppressor has a live C successor. -/
def CurrentRecordGeometry (C : Set X) (a : X) (s : ℝ) : Prop :=
  BirthMember C a s ∨ VertexServed C a s ∨
  ∃ (x w z : X) (t u : ℝ), t ≤ 8 * s ∧ dist a x ≤ 20 * s ∧ dist x w ≤ t ∧
    ReplacementPath w t z u ∧ BirthMember C z u

theorem currentRecord_bound {C : Set X} {a : X} {s : ℝ}
    (h : CurrentRecordGeometry C a s) : ∃ c ∈ C, dist a c ≤ 124 * s := by
  rcases h with member | served | ⟨x, w, z, t, u, ht, hax, hxw, path, member⟩
  · obtain ⟨c, hc, hac⟩ := birthMember_bound member
    exact ⟨c, hc, by linarith [dist_nonneg (x := a) (y := c)]⟩
  · obtain ⟨c, hc, hac⟩ := served
    exact ⟨c, hc, by linarith [dist_nonneg (x := a) (y := c)]⟩
  · obtain ⟨_, hut, hmove⟩ := replacementPath_bound path
    obtain ⟨c, hc, hzc⟩ := birthMember_bound member
    exact ⟨c, hc, by
      linarith [dist_triangle a x w, dist_triangle a w z, dist_triangle a z c,
        dist_nonneg (x := a) (y := x)]⟩

/-- Historical evidence survives through its current successor. -/
def RecordEvidence (C : Set X) (a : X) (s : ℝ) : Prop :=
  ∃ (b : X) (t : ℝ), ReplacementPath a s b t ∧ CurrentRecordGeometry C b t

theorem recordEvidence_bound {C : Set X} {a : X} {s : ℝ}
    (h : RecordEvidence C a s) : ∃ c ∈ C, dist a c ≤ 127 * s := by
  obtain ⟨b, t, path, curr⟩ := h
  obtain ⟨_, hts, hmove⟩ := replacementPath_bound path
  obtain ⟨c, hc, hbc⟩ := currentRecord_bound curr
  exact ⟨c, hc, by linarith [dist_triangle a b c]⟩

/-- Evidence for an active demand, one suppressed during the epoch, or one
set aside at rollover. In the second case x is a vertex and w the stored
record site. They coincide when the suppressing vertex is a B record. -/
def DemandGeometry (C : Set X) (y : X) (R : ℝ) : Prop :=
  (∃ (z : X) (s : ℝ), s ≤ 2 * R ∧ dist y z ≤ 20 * R ∧ VertexServed C z s) ∨
  (∃ (x w : X) (u : ℝ), u ≤ 400 * R ∧ dist y x ≤ 400 * R ∧ dist x w ≤ u ∧
    RecordEvidence C w u) ∨
  (∃ (a x w : X) (s t : ℝ), s ≤ 2 * R ∧ dist y a ≤ 12 * R ∧ t ≤ 8 * s ∧
    dist a x ≤ 20 * s ∧ dist x w ≤ t ∧ RecordEvidence C w t)

theorem demandGeometry_cover {C : Set X} {y : X} {R : ℝ}
    (h : DemandGeometry C y R) : ∃ c ∈ C, dist y c ≤ 51600 * R := by
  rcases h with ⟨z, s, hs, hyz, c, hc, hzc⟩ |
    ⟨x, w, u, hu, hyx, hxw, ev⟩ | ⟨a, x, w, s, t, hs, hya, ht, hax, hxw, ev⟩
  · have active : dist y c ≤ 36 * R := by linarith [dist_triangle y z c]
    exact ⟨c, hc, by linarith [dist_nonneg (x := y) (y := c)]⟩
  · obtain ⟨c, hc, hwc⟩ := recordEvidence_bound ev
    exact ⟨c, hc, by linarith [dist_triangle y x w, dist_triangle y w c]⟩
  · obtain ⟨c, hc, hwc⟩ := recordEvidence_bound ev
    have rollover : dist y c ≤ 2100 * R := by
      linarith [dist_triangle y a x, dist_triangle y x w, dist_triangle y w c]
    exact ⟨c, hc, by linarith [dist_nonneg (x := y) (y := c)]⟩

/-- One common agent suffices for passing from a representative to a coalition.
The radius comparison is only needed at the candidate alternative y. -/
theorem insertionPF_of_geometry {I : Type*} {C : Set X} {w : X} {r : ℝ}
    (loc : I → X) (S : Finset I) (y : X)
    (shared : ∃ j ∈ S, dist (loc j) w ≤ r)
    (minimal : ∀ R : ℝ, (∀ j ∈ S, dist (loc j) y ≤ R) → r ≤ R)
    (h : DemandGeometry C w r) :
    ∃ i ∈ S, ∃ c ∈ C, dist (loc i) c ≤ 51603 * dist (loc i) y := by
  obtain ⟨j, hj, hjw⟩ := shared
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image S (fun k => dist (loc k) y) ⟨j, hj⟩
  have hr := minimal _ hmax
  obtain ⟨c, hc, hwc⟩ := demandGeometry_cover h
  have hjy : dist y (loc j) ≤ dist (loc i) y := by
    rw [dist_comm]
    exact hmax j hj
  refine ⟨i, hi, c, hc, ?_⟩
  linarith only [hr, hwc, hjy, hjw, dist_triangle (loc i) y (loc j),
    dist_triangle (loc i) (loc j) w, dist_triangle (loc i) w c]

#print axioms replacementPath_bound
#print axioms insertion_net_bound
#print axioms transferred_base_bound
#print axioms birthMember_bound
#print axioms currentRecord_bound
#print axioms recordEvidence_bound

#print axioms demandGeometry_cover
#print axioms insertionPF_of_geometry

end InsertionPF

end
