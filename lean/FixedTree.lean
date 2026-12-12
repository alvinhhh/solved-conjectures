import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Order.Lattice.Nat

/-!
# Connected subtraction of a fixed size on trees

Dailly, doctoral thesis, §5.6.2, Open Question 5.37.
Positions are the surviving vertices in one fixed ambient graph. All graph
tests use induced graphs, so the edge set updates with the surviving vertices.
-/

open SimpleGraph
namespace FixedTree

variable {V : Type*} {G : SimpleGraph V}

/-- Any two vertices of a preconnected induced graph have a simple
ambient path lying entirely inside the vertex set. -/
private theorem path_inside {A : Set V} (hA : (G.induce A).Preconnected)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
    ∃ p : G.Path x y, ∀ z ∈ p.val.support, z ∈ A := by
  obtain ⟨q, hq⟩ := hA.exists_isPath ⟨x, hx⟩ ⟨y, hy⟩
  let f : G.induce A →g G := (Embedding.induce A).toHom
  refine ⟨⟨q.map f, hq.map (show Function.Injective f from Subtype.val_injective)⟩, ?_⟩
  change ∀ z ∈ (q.map f).support, z ∈ A
  rw [Walk.support_map]
  intro z hz
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
  exact w.property

/-- Intersection preserves preconnectivity because ambient paths are unique.
This includes the case of an empty intersection. -/
theorem inter_preconnected (hf : G.IsAcyclic) {A B : Set V}
    (ha : (G.induce A).Preconnected) (hb : (G.induce B).Preconnected) :
    (G.induce (A ∩ B)).Preconnected := by
  rintro ⟨x, hxa, hxb⟩ ⟨y, hya, hyb⟩
  obtain ⟨p, hp⟩ := path_inside ha hxa hya
  obtain ⟨q, hq⟩ := path_inside hb hxb hyb
  have he := (hf.subsingleton_path x y).elim p q
  subst q
  exact (p.val.induce (A ∩ B) fun z hz => ⟨hp z hz, hq z hz⟩).reachable

/-- A route inside a set missing either endpoint survives edge deletion. -/
private theorem bypass {A : Set V} {x y u v : V}
    (h : (G.induce A).Preconnected) (hx : x ∈ A) (hy : y ∈ A)
    (hmiss : u ∉ A ∨ v ∉ A) :
    (G.deleteEdges {s(u, v)}).Reachable x y := by
  let f : G.induce A →g G.deleteEdges {s(u, v)} := {
    toFun := Subtype.val
    map_rel' := by
      intro a b hab
      refine deleteEdges_adj.mpr ⟨hab, ?_⟩
      intro he
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hmiss.elim (· a.property) (· b.property)
      · exact hmiss.elim (· b.property) (· a.property) }
  exact (h ⟨x, hx⟩ ⟨y, hy⟩).map f

/-- Two connected bipartitions cannot have all four regions nonempty.
Cross the first cut inside B. The other three pieces would supply a detour
around that crossing edge, contradicting acyclicity. -/
private theorem no_crossing (hf : G.IsAcyclic) {A B T U : Set V}
    (ha : (G.induce A).Preconnected) (hb : (G.induce B).Preconnected)
    (ht : (G.induce T).Preconnected) (hu : (G.induce U).Preconnected)
    (hat : ∀ a ∈ A, a ∉ T) (hbu : ∀ b ∈ B, b ∉ U)
    (hbt : ∀ b ∈ B, b ∉ A → b ∈ T)
    {x y z w : V} (hxa : x ∈ A) (hxb : x ∈ B) (hyb : y ∈ B) (hyt : y ∈ T)
    (hza : z ∈ A) (hzu : z ∈ U) (hwt : w ∈ T) (hwu : w ∈ U) : False := by
  obtain ⟨p⟩ := hb ⟨x, hxb⟩ ⟨y, hyb⟩
  obtain ⟨e, _, he, he'⟩ := p.exists_boundary_dart {a | a.val ∈ A}
    hxa (fun hy => hat y hy hyt)
  have huv : G.Adj e.fst.val e.snd.val := e.adj
  apply (isAcyclic_iff_forall_adj_isBridge.mp hf huv)
  exact (bypass ha he hza (.inr he')).trans <|
    (bypass hu hzu hwu (.inl (hbu _ e.fst.property))).trans <|
    bypass ht hwt (hbt _ e.snd.property he') (.inl (hat _ he))

variable [DecidableEq V] {d : ℕ} {S T U : Finset V}

/-- Delete exactly d vertices, inducing a connected graph, leaving a
connected or empty graph. Preconnected means every pair is reachable. -/
structure Move (G : SimpleGraph V) (d : ℕ) (S T : Finset V) : Prop where
  sub : T ⊆ S
  size : (S \ T).card = d
  removed : (G.induce (↑(S \ T) : Set V)).Connected
  remains : (G.induce (↑T : Set V)).Preconnected

/-- The empty remainder is legal precisely when the current graph
is connected and the entire position has the prescribed size. -/
theorem move_empty_iff :
    Move G d S ∅ ↔ S.card = d ∧ (G.induce (↑S : Set V)).Connected := by
  constructor
  · intro h
    have hg := h.removed
    rw [Finset.sdiff_empty] at hg
    exact ⟨by simpa using h.size, hg⟩
  · rintro ⟨hc, hg⟩
    refine ⟨Finset.empty_subset _, by simpa using hc, ?_, ?_⟩
    · rw [Finset.sdiff_empty]
      exact hg
    rintro ⟨v, hv⟩
    exact (Finset.notMem_empty v hv).elim

/-- Every nonempty option in a forest is a tree with the inherited edges. -/
theorem Move.tree_or_empty (h : Move G d S T) (hf : G.IsAcyclic) :
    (G.induce (↑T : Set V)).IsTree ∨ T = ∅ := by
  rcases T.eq_empty_or_nonempty with he | ⟨v, hv⟩
  · exact .inr he
  · have hc : (G.induce (↑T : Set V)).Connected :=
      { preconnected := h.remains, nonempty := ⟨⟨v, hv⟩⟩ }
    exact .inl { connected := hc, isAcyclic := hf.induce _ }

theorem Move.count (h : Move G d S T) : d + T.card = S.card :=
  h.size ▸ Finset.card_sdiff_add_card_eq_card h.sub

theorem Move.lt (h : Move G d S T) (hd : 0 < d) : T.card < S.card := by
  have := h.count
  omega


/-- With at least 2d vertices, every distinct alternative deletion is
entirely available after the first move. -/
theorem persists (hf : G.IsAcyclic) (ht : Move G d S T) (hu : Move G d S U)
    (hne : T ≠ U) (hbig : 2 * d ≤ S.card) : S \ U ⊆ T := by
  have heq : T.card = U.card := Nat.add_left_cancel (ht.count.trans hu.count.symm)
  obtain ⟨y, hyt, hyu⟩ := Finset.not_subset.mp
    (show ¬ T ⊆ U from fun h => hne (Finset.eq_of_subset_of_card_le h heq.ge))
  obtain ⟨z, hzu, hzt⟩ := Finset.not_subset.mp
    (show ¬ U ⊆ T from fun h => hne (Finset.eq_of_subset_of_card_le h heq.le).symm)
  intro x hxb
  by_contra hxt
  have hnt : ¬ T ⊆ S \ U := by
    intro h
    have hc := ht.count
    have hb := hu.size
    have h' : T = S \ U := Finset.eq_of_subset_of_card_le h (by omega)
    exact hxt (h'.symm ▸ hxb)
  obtain ⟨w, hwt, hwb⟩ := Finset.not_subset.mp hnt
  have hwu : w ∈ U := by
    by_contra h
    exact hwb (Finset.mem_sdiff.mpr ⟨ht.sub hwt, h⟩)
  apply no_crossing hf ht.removed.preconnected hu.removed.preconnected
    ht.remains hu.remains (x := x) (y := y) (z := z) (w := w)
  · exact fun _ ha => (Finset.mem_sdiff.mp ha).2
  · exact fun _ hb => (Finset.mem_sdiff.mp hb).2
  · intro b hb hna
    by_contra h
    exact hna (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hb).1, h⟩)
  · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxb).1, hxt⟩
  · exact hxb
  · exact Finset.mem_sdiff.mpr ⟨ht.sub hyt, hyu⟩
  · exact hyt
  · exact Finset.mem_sdiff.mpr ⟨hu.sub hzu, hzt⟩
  · exact hzu
  · exact hwt
  · exact hwu

theorem move_inter (hf : G.IsAcyclic) (ht : Move G d S T) (hu : Move G d S U)
    (hne : T ≠ U) (hbig : 2 * d ≤ S.card) : Move G d T (T ∩ U) := by
  have hsub := persists hf ht hu hne hbig
  have he : T \ (T ∩ U) = S \ U := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    exact ⟨fun h => ⟨ht.sub h.1, fun hu' => h.2 ⟨h.1, hu'⟩⟩,
      fun h => ⟨hsub (Finset.mem_sdiff.mpr h), fun hi => h.2 hi.2⟩⟩
  refine ⟨Finset.inter_subset_left, he.symm ▸ hu.size, ?_, ?_⟩
  · rw [he]
    exact hu.removed
  · rw [Finset.coe_inter]
    exact inter_preconnected hf ht.remains hu.remains

theorem diamond (hf : G.IsAcyclic) (ht : Move G d S T) (hu : Move G d S U)
    (hne : T ≠ U) (hbig : 2 * d ≤ S.card) :
    Move G d T (T ∩ U) ∧ Move G d U (T ∩ U) := by
  exact ⟨move_inter hf ht hu hne hbig,
    Finset.inter_comm U T ▸ move_inter hf hu ht hne.symm hbig⟩

/-- A maximal play is either stopped at a position without moves or
a legal move followed by a maximal play. Its index counts the moves. -/
inductive Maximal (G : SimpleGraph V) (d : ℕ) : Finset V → ℕ → Prop
  | stop {S : Finset V} (h : ¬ ∃ T, Move G d S T) : Maximal G d S 0
  | step {S T : Finset V} {n : ℕ} (move : Move G d S T) (tail : Maximal G d T n) :
      Maximal G d S (n + 1)

theorem wellFounded_move (G : SimpleGraph V) (hd : 0 < d) :
    WellFounded (fun T S => Move G d S T) :=
  Subrelation.wf (fun h => Move.lt h hd) (measure (@Finset.card V)).wf

theorem exists_maximal (G : SimpleGraph V) (hd : 0 < d) (S : Finset V) :
    ∃ n, Maximal G d S n := by
  induction S using (wellFounded_move G hd).induction with
  | h S ih =>
    by_cases h : ∃ T, Move G d S T
    · obtain ⟨T, ht⟩ := h
      obtain ⟨n, hn⟩ := ih T ht
      exact ⟨n + 1, .step ht hn⟩
    · exact ⟨0, .stop h⟩

theorem small_terminal (h : S.card < d) : ¬ ∃ T, Move G d S T := by
  rintro ⟨T, ht⟩
  have := ht.count
  omega

/-- Equal length does not require equality of terminal vertex sets. -/
theorem maximal_unique (hf : G.IsAcyclic) (hd : 0 < d) {n m : ℕ}
    (hn : Maximal G d S n) (hm : Maximal G d S m) : n = m := by
  induction S using (wellFounded_move G hd).induction generalizing n m with
  | h S ih =>
    cases hn with
    | stop h =>
      cases hm with
      | stop => rfl
      | step hu _ => exact (h ⟨_, hu⟩).elim
    | @step _ T i ht hi =>
      cases hm with
      | stop h => exact (h ⟨_, ht⟩).elim
      | @step _ U j hu hj =>
        apply congrArg Nat.succ
        by_cases he : T = U
        · subst U
          exact ih T ht hi hj
        by_cases hbig : 2 * d ≤ S.card
        · obtain ⟨ht', hu'⟩ := diamond hf ht hu he hbig
          obtain ⟨k, hk⟩ := exists_maximal G hd (T ∩ U)
          exact (ih T ht hi (.step ht' hk)).trans (ih U hu (.step hu' hk) hj)
        · have htc := ht.count
          have huc := hu.count
          exact (ih T ht hi (.stop (small_terminal (by omega)))).trans
            (ih U hu (.stop (small_terminal (by omega))) hj)

theorem unique_length (hf : G.IsAcyclic) (hd : 0 < d) (S : Finset V) :
    ∃! n, Maximal G d S n := by
  obtain ⟨n, hn⟩ := exists_maximal G hd S
  exact ⟨n, hn, fun _ hm => maximal_unique hf hd hm hn⟩


/-! ## Normal play for well-founded games

The relation is written with the option first, as in WellFounded.
Both recursive definitions are independent of the play length.
-/

section Games

variable {α : Type*} {R : α → α → Prop}

/-- The Sprague-Grundy recursion: the least natural missing from the
option values. We explicitly prove leastness below, including existence. -/
noncomputable def grundy (hw : WellFounded R) (s : α) : ℕ :=
  hw.fix (C := fun _ => ℕ) (fun _ rec =>
    sInf {n : ℕ | ∀ t h, rec t h ≠ n}) s

theorem grundy_eq (hw : WellFounded R) (s : α) :
    grundy hw s = sInf {n : ℕ | ∀ t, R t s → grundy hw t ≠ n} := by
  rw [grundy, WellFounded.fix_eq]
  rfl

/-- The next player can win iff some move leaves the opponent unable to win. -/
def nextWins (hw : WellFounded R) (s : α) : Prop :=
  hw.fix (C := fun _ => Prop) (fun _ rec => ∃ t h, ¬ rec t h) s

theorem nextWins_iff (hw : WellFounded R) (s : α) :
    nextWins hw s ↔ ∃ t, R t s ∧ ¬ nextWins hw t := by
  rw [nextWins, WellFounded.fix_eq]
  exact ⟨fun ⟨t, h, hn⟩ => ⟨t, h, hn⟩, fun ⟨t, h, hn⟩ => ⟨t, h, hn⟩⟩

/-- A length function counts down by exactly one and ends at zero. -/
structure CountsDown (R : α → α → Prop) (L : α → ℕ) : Prop where
  step : ∀ {t s}, R t s → L s = L t + 1
  stop : ∀ {s}, (¬ ∃ t, R t s) → L s = 0

variable {L : α → ℕ}

theorem CountsDown.wf (h : CountsDown R L) : WellFounded R :=
  Subrelation.wf (fun hts => show L _ < L _ by rw [h.step hts]; omega) (measure L).wf

/-- Every option has the opposite parity. If an odd position has
value 1, there really is a move witnessing that 0 is attained. -/
theorem CountsDown.values (h : CountsDown R L) (hw : WellFounded R) (s : α) :
    grundy hw s = L s % 2 ∧ (nextWins hw s ↔ L s % 2 = 1) := by
  induction s using hw.induction with
  | h s ih =>
    have canMove : L s % 2 = 1 → ∃ t, R t s := by
      intro ho
      by_contra hn
      have := h.stop hn
      omega
    constructor
    · rw [grundy_eq]
      apply IsLeast.csInf_eq
      constructor
      · intro t ht
        rw [(ih t ht).1, h.step ht]
        omega
      · intro n hn
        change ∀ t, R t s → grundy hw t ≠ n at hn
        by_contra! hlt
        have ho : L s % 2 = 1 := by omega
        obtain ⟨t, ht⟩ := canMove ho
        apply hn t ht
        rw [(ih t ht).1]
        have := h.step ht
        omega
    · rw [nextWins_iff]
      constructor
      · rintro ⟨t, ht, hn⟩
        rw [(ih t ht).2] at hn
        have := h.step ht
        omega
      · intro ho
        obtain ⟨t, ht⟩ := canMove ho
        refine ⟨t, ht, ?_⟩
        rw [(ih t ht).2]
        have := h.step ht
        omega

/-- Dailly's three cases, with nonterminality explicit in the last two. -/
def Trichotomy (hw : WellFounded R) (s : α) : Prop :=
  ((¬ ∃ t, R t s) ∧ grundy hw s = 0) ∨
  ((∃ t, R t s) ∧ (∀ t, R t s → nextWins hw t) ∧ grundy hw s = 0) ∨
  ((∃ t, R t s) ∧ (∀ t, R t s → ¬ nextWins hw t) ∧ grundy hw s = 1)

theorem CountsDown.trichotomy (h : CountsDown R L) (hw : WellFounded R) (s : α) :
    Trichotomy hw s := by
  have hg := (h.values hw s).1
  by_cases hs : ∃ t, R t s
  · by_cases ho : L s % 2 = 1
    · refine .inr (.inr ⟨hs, ?_, hg.trans ho⟩)
      intro t ht
      rw [(h.values hw t).2]
      have := h.step ht
      omega
    · refine .inr (.inl ⟨hs, ?_, by omega⟩)
      intro t ht
      rw [(h.values hw t).2]
      have := h.step ht
      omega
  · exact .inl ⟨hs, by rw [hg, h.stop hs]⟩

/-- Disjunctive sum of finitely many positions. Each move changes precisely
one entry, keeping the other entries and their order. -/
inductive SumMove (R : α → α → Prop) : List α → List α → Prop
  | head {x y : α} {xs : List α} (h : R y x) : SumMove R (y :: xs) (x :: xs)
  | tail {x : α} {xs ys : List α} (h : SumMove R ys xs) : SumMove R (x :: ys) (x :: xs)

theorem CountsDown.sum (h : CountsDown R L) :
    CountsDown (SumMove R) (fun xs => (xs.map L).sum) where
  step := by
    intro ys xs hm
    induction hm with
    | head hr =>
      simp only [List.map_cons, List.sum_cons, h.step hr]
      omega
    | tail _ ih =>
      simp only [List.map_cons, List.sum_cons]
      omega
  stop := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hn
      have hx : L x = 0 := h.stop (by
        rintro ⟨y, hy⟩
        exact hn ⟨y :: xs, .head hy⟩)
      have hxs := ih (by
        rintro ⟨ys, hy⟩
        exact hn ⟨x :: ys, .tail hy⟩)
      simp [hx, hxs]

end Games

/-- Pick a maximal play length. Uniqueness makes the choice immaterial. -/
noncomputable def lengthOf (G : SimpleGraph V) (hd : 0 < d) (S : Finset V) : ℕ :=
  (exists_maximal G hd S).choose

theorem lengthOf_spec (G : SimpleGraph V) (hd : 0 < d) (S : Finset V) :
    Maximal G d S (lengthOf G hd S) := (exists_maximal G hd S).choose_spec

theorem countsDown (hf : G.IsAcyclic) (hd : 0 < d) :
    CountsDown (fun T S => Move G d S T) (lengthOf G hd) where
  step ht := maximal_unique hf hd (lengthOf_spec G hd _) (.step ht (lengthOf_spec G hd _))
  stop h := maximal_unique hf hd (lengthOf_spec G hd _) (.stop h)

theorem value_of_maximal (hf : G.IsAcyclic) (hd : 0 < d) {n : ℕ}
    (hn : Maximal G d S n) :
    grundy (wellFounded_move G hd) S = n % 2 ∧
    (nextWins (wellFounded_move G hd) S ↔ n % 2 = 1) := by
  rw [maximal_unique hf hd hn (lengthOf_spec G hd S)]
  exact (countsDown hf hd).values _ _

/-- Open Question 5.37 for every finite tree and every positive size.
The full starting position is the set of all vertices. -/
theorem dailly_537 [Fintype V] (ht : G.IsTree) (hd : 0 < d) :
    (∃! n, Maximal G d Finset.univ n) ∧
    Trichotomy (wellFounded_move G hd) Finset.univ :=
  ⟨unique_length ht.isAcyclic hd _, (countsDown ht.isAcyclic hd).trichotomy _ _⟩

/-- Forest consequence for the disjunctive sum convention. The list gives
the surviving vertex set in each component, including exhausted entries.
The result works for any list of finite positions in an acyclic graph. -/
theorem forest_sum (hf : G.IsAcyclic) (hd : 0 < d) (xs : List (Finset V)) :
    grundy (countsDown hf hd).sum.wf xs = (xs.map (lengthOf G hd)).sum % 2 ∧
    (nextWins (countsDown hf hd).sum.wf xs ↔ (xs.map (lengthOf G hd)).sum % 2 = 1) :=
  (countsDown hf hd).sum.values _ _

end FixedTree

#print axioms FixedTree.move_empty_iff
#print axioms FixedTree.Move.tree_or_empty
#print axioms FixedTree.wellFounded_move
#print axioms FixedTree.diamond
#print axioms FixedTree.unique_length
#print axioms FixedTree.value_of_maximal
#print axioms FixedTree.dailly_537
#print axioms FixedTree.forest_sum
