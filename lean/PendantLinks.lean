import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card

/-!
# Linking prescribed segments through a common neighbourhood

The type β indexes the vertices of B. The finset A is the neighbourhood of
the centre in the prescribed colour. A vertex b of B has neighbours D b in A
and internal degree at most d b. All segment indices are zero-based.
-/

namespace PendantLinks

open Finset

variable {α β : Type*} [DecidableEq α] {n h k : ℕ}

/-- An ordered choice is possible when each set beats the number of earlier choices. -/
private theorem greedy {m : ℕ} (C : Fin m → Finset α)
    (room : ∀ i, i.val < (C i).card) :
    ∃ f : Fin m → α, Function.Injective f ∧ ∀ i, f i ∈ C i := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨f, hf, hmem⟩ := ih (fun i => C i.castSucc) (fun i => room i.castSucc)
    have hlt : (univ.image f).card < (C (Fin.last m)).card := by
      rw [card_image_of_injective _ hf, card_fin]
      exact room (Fin.last m)
    obtain ⟨a, ha, fresh⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hout : a ∉ Set.range f := by
      rintro ⟨i, rfl⟩
      exact fresh (mem_image_of_mem f (mem_univ i))
    refine ⟨Fin.snoc f a, Fin.snoc_injective_of_injective hf hout, ?_⟩
    rw [Fin.forall_fin_succ']
    exact ⟨fun i => by rw [Fin.snoc_castSucc]; exact hmem i,
      by rw [Fin.snoc_last]; exact ha⟩

/-- Exactly m distinct vertices have been used, so any k of the remaining
vertices of A can serve as leaves when the budget permits. -/
theorem spare_leaves {m : ℕ} (A : Finset α) (f : Fin m → α)
    (hf : Function.Injective f) (hA : ∀ i, f i ∈ A) (budget : m + k ≤ A.card) :
    (A \ univ.image f).card = A.card - m ∧
    ∃ L : Finset α, L ⊆ A ∧ L.card = k ∧ ∀ i, f i ∉ L := by
  have hsub : univ.image f ⊆ A := image_subset_iff.mpr fun i _ => hA i
  have hrem : (A \ univ.image f).card = A.card - m := by
    rw [card_sdiff_of_subset hsub, card_image_of_injective _ hf, card_fin]
  obtain ⟨L, hL, hcard⟩ := exists_subset_card_eq (show k ≤ (A \ univ.image f).card by omega)
  refine ⟨hrem, L, fun a ha => (mem_sdiff.mp (hL ha)).1, hcard, ?_⟩
  exact fun i hi => (mem_sdiff.mp (hL hi)).2 (mem_image_of_mem f (mem_univ i))

/-- Connector i meets the start of segment i, and connector i+1 meets its end.
Thus each internal connector meets both incident segments. The two outer
connectors also lie in A. The k leaves are distinct and avoid every connector. -/
def Linked (A : Finset α) (D : β → Finset α) (s e : Fin (n + 1) → β) (k : ℕ) : Prop :=
  ∃ c : Fin (n + 2) → α, Function.Injective c ∧ (∀ j, c j ∈ A) ∧
    (∀ i, c i.castSucc ∈ D (s i) ∧ c i.succ ∈ D (e i)) ∧
    ∃ L : Finset α, L ⊆ A ∧ L.card = k ∧ ∀ j, c j ∉ L

/-- Inclusion-exclusion transfers the saved degree to common neighbours. -/
theorem common_neighbours {A X Y : Finset α} {a b r : ℕ}
    (hA : A.card = h) (hX : X ⊆ A) (hY : Y ⊆ A)
    (cx : h ≤ X.card + a) (cy : h ≤ Y.card + b)
    (saving : a + b + r ≤ h) : r ≤ (X ∩ Y).card := by
  have hu := card_le_card (union_subset hX hY)
  have he := card_union_add_card_inter X Y
  omega

/-- The first endpoint needs one choice, join i needs i+2 choices, and the
last endpoint needs n+2 choices for n+1 segments. -/
theorem links_of_savings {A : Finset α} {D : β → Finset α} {d : β → ℕ}
    {s e : Fin (n + 1) → β} (hA : A.card = h) (sub : ∀ b, D b ⊆ A)
    (cap : ∀ b, h ≤ (D b).card + d b)
    (first : d (s 0) + 1 ≤ h)
    (joins : ∀ i : Fin n, d (e i.castSucc) + d (s i.succ) + (i.val + 2) ≤ h)
    (last : d (e (Fin.last n)) + (n + 2) ≤ h)
    (budget : n + 2 + k ≤ h) : Linked A D s e k := by
  let mid : Fin n → Finset α := fun i => D (e i.castSucc) ∩ D (s i.succ)
  let tail : Fin (n + 1) → Finset α := Fin.snoc mid (D (e (Fin.last n)))
  let C : Fin (n + 2) → Finset α := Fin.cons (D (s 0)) tail
  have room : ∀ j, j.val < (C j).card := by
    rw [Fin.forall_fin_succ]
    constructor
    · simp only [C, Fin.cons_zero, Fin.val_zero]
      have := cap (s 0)
      omega
    · rw [Fin.forall_fin_succ']
      constructor
      · intro i
        simp only [C, tail, Fin.cons_succ, Fin.snoc_castSucc, Fin.val_succ, Fin.val_castSucc]
        exact common_neighbours hA (sub _) (sub _) (cap _) (cap _) (joins i)
      · simp only [C, tail, Fin.cons_succ, Fin.snoc_last, Fin.val_succ, Fin.val_last]
        have := cap (e (Fin.last n))
        omega
  obtain ⟨c, hc, hit⟩ := greedy C room
  have start : ∀ i : Fin (n + 1), c i.castSucc ∈ D (s i) := by
    rw [Fin.forall_fin_succ]
    constructor
    · simpa only [C, Fin.cons_zero, Fin.castSucc_zero] using hit 0
    · intro i
      have hi := hit i.castSucc.succ
      simp only [C, tail, Fin.cons_succ, Fin.snoc_castSucc, mid, mem_inter] at hi
      exact hi.2
  have finish : ∀ i : Fin (n + 1), c i.succ ∈ D (e i) := by
    rw [Fin.forall_fin_succ']
    constructor
    · intro i
      have hi := hit i.castSucc.succ
      simp only [C, tail, Fin.cons_succ, Fin.snoc_castSucc, mid, mem_inter] at hi
      exact hi.1
    · simpa only [C, tail, Fin.cons_succ, Fin.snoc_last] using hit (Fin.last n).succ
  have inside : ∀ j, c j ∈ A := by
    rw [Fin.forall_fin_succ]
    exact ⟨sub _ (start 0), fun i => sub _ (finish i)⟩
  exact ⟨c, hc, inside, fun i => ⟨start i, finish i⟩,
    (spare_leaves A c hc inside (by omega)).2⟩

/-- Number of B vertices deleted before the segment with zero-based index i.
The sizes p are measured before trimming the first and last paths. -/
def removed (p : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range i, p j

/-- Total possible neighbours on the earlier paths for one remaining vertex. -/
def allowance (p : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range i, (p j - 1) / 2

private theorem pair_prefix {p : ℕ → ℕ} {i : ℕ}
    (pos : ∀ j < i, 0 < p j) :
    2 * allowance p i + i ≤ removed p i := by
  induction i with
  | zero => simp [allowance, removed]
  | succ i ih =>
    have prev := ih (fun j hj => pos j (Nat.lt_succ_of_lt hj))
    have hi := pos i i.lt_succ_self
    unfold allowance removed at prev ⊢
    rw [sum_range_succ, sum_range_succ]
    omega

private theorem single_prefix {p : ℕ → ℕ} {i : ℕ}
    (hi : 0 < i) (two : 2 ≤ p 0) (pos : ∀ j < i, 0 < p j) :
    allowance p i + (i + 1) ≤ removed p i := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · rw [allowance, removed, sum_range_one, sum_range_one]
      omega
    · have prev := ih hi' (fun j hj => pos j (Nat.lt_succ_of_lt hj))
      have hj := pos i i.lt_succ_self
      unfold allowance removed at prev ⊢
      rw [sum_range_succ, sum_range_succ]
      omega

/-- The residual endpoint estimate saves two places. Each deleted path
saves at least one more even after paying for both endpoints. -/
theorem join_saving {p : ℕ → ℕ} {i dx dz rx rz : ℕ}
    (pos : ∀ j < i, 0 < p j)
    (hx : dx ≤ rx + allowance p i) (hz : dz ≤ rz + allowance p i)
    (pair : removed p i + rx + rz + 2 ≤ h) :
    dx + dz + (i + 2) ≤ h := by
  have := pair_prefix pos
  omega

/-- One residual place and the savings on deleted paths give the last
endpoint an extra choice, since the first path has at least two vertices. -/
theorem last_saving {p : ℕ → ℕ} {i dx rx : ℕ}
    (hi : 0 < i) (two : 2 ≤ p 0) (pos : ∀ j < i, 0 < p j)
    (hx : dx ≤ rx + allowance p i)
    (single : removed p i + rx + 1 ≤ h) :
    dx + (i + 2) ≤ h := by
  have := single_prefix hi two pos
  omega

/-- Estimate (1) for the actual neighbour sets of endpoints x and z.
Here i counts the paths removed before the path ending at x. -/
theorem join_choices {p : ℕ → ℕ} {i dx dz rx rz : ℕ}
    {A X Z : Finset α} (hA : A.card = h) (hX : X ⊆ A) (hZ : Z ⊆ A)
    (cx : h ≤ X.card + dx) (cz : h ≤ Z.card + dz)
    (pos : ∀ j < i, 0 < p j)
    (hx : dx ≤ rx + allowance p i) (hz : dz ≤ rz + allowance p i)
    (pair : removed p i + rx + rz + 2 ≤ h) :
    i + 2 ≤ (X ∩ Z).card :=
  common_neighbours hA hX hZ cx cz (join_saving pos hx hz pair)

private theorem split_sum (p : ℕ → ℕ) (i : ℕ) :
    allowance p i + (∑ j ∈ range i, (p j - (p j - 1) / 2)) = removed p i := by
  induction i with
  | zero => simp [allowance, removed]
  | succ i ih =>
    unfold allowance removed at ih ⊢
    rw [sum_range_succ, sum_range_succ, sum_range_succ]
    omega

omit [DecidableEq α] in
/-- Both inequalities of (2), retaining the full saving on every path. -/
theorem last_choices {p : ℕ → ℕ} {i dx rx : ℕ} {X : Finset α}
    (cx : h ≤ X.card + dx)
    (hi : 0 < i) (two : 2 ≤ p 0) (pos : ∀ j < i, 0 < p j)
    (hx : dx ≤ rx + allowance p i)
    (single : removed p i + rx + 1 ≤ h) :
    i + 2 ≤ 1 + (∑ j ∈ range i, (p j - (p j - 1) / 2)) ∧
    1 + (∑ j ∈ range i, (p j - (p j - 1) / 2)) ≤ X.card := by
  have hs := split_sum p i
  have hp := single_prefix hi two pos
  omega

/-- Original path sizes and residual degrees suffice for all the choices.
Only the end of a path and the start of the next need a pair estimate.
The terminal estimate only applies when at least one path was deleted. -/
theorem links_of_residual_bounds {A : Finset α} {D : β → Finset α} {d : β → ℕ}
    {s e : Fin (n + 1) → β} {p : ℕ → ℕ} {r : Fin (n + 1) → β → ℕ}
    {ℓ : ℕ} (hA : A.card = h) (sub : ∀ b, D b ⊆ A)
    (cap : ∀ b, h ≤ (D b).card + d b)
    (hn : 0 < n) (two : 2 ≤ p 0) (pos : ∀ j < n, 0 < p j)
    (first : d (s 0) + 1 ≤ h)
    (ends : ∀ i, d (e i) ≤ r i (e i) + allowance p i.val)
    (next : ∀ i : Fin n, d (s i.succ) ≤ r i.castSucc (s i.succ) + allowance p i.val)
    (pairs : ∀ i : Fin n, removed p i.val + r i.castSucc (e i.castSucc) +
      r i.castSucc (s i.succ) + 2 ≤ h)
    (single : removed p n + r (Fin.last n) (e (Fin.last n)) + 1 ≤ h)
    (count : n + 1 ≤ ℓ - 2) (size : h = k + ℓ - 1) : Linked A D s e k := by
  apply links_of_savings hA sub cap first
  · intro i
    exact join_saving (fun j hj => pos j (Nat.lt_trans hj i.isLt))
      (ends i.castSucc) (next i) (pairs i)
  · exact last_saving hn two pos (ends (Fin.last n)) single
  · omega

private theorem prefix_edges {p : ℕ → ℕ} {i : ℕ}
    (edges : 4 ≤ p 0 + p 1) (hi : 2 ≤ i) (pos : ∀ j < i, 0 < p j) :
    i + 2 ≤ removed p i := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : 2 ≤ i
    · have prev := ih h (fun j hj => pos j (Nat.lt_succ_of_lt hj))
      have hp := pos i i.lt_succ_self
      unfold removed at prev ⊢
      rw [sum_range_succ]
      omega
    · have h1 : i = 1 := by omega
      subst i
      simpa [removed, sum_range_succ] using edges

/-- If n+1 is the first number of paths reaching the target, two edges
on the first two original paths already ensure enough room for the leaves.
Only minimality at the putative cut-off is needed. -/
theorem segment_bound {p : ℕ → ℕ} {ℓ : ℕ}
    (hl : 4 ≤ ℓ) (edges : 4 ≤ p 0 + p 1) (pos : ∀ j < n, 0 < p j)
    (minimal : ∀ i ≤ n, removed p i + i - 1 < 2 * ℓ - 3) :
    n + 1 ≤ ℓ - 2 := by
  by_contra hex
  have hle : ℓ - 2 ≤ n := by omega
  have low := prefix_edges (i := ℓ - 2) edges (by omega)
    (fun j hj => pos j (Nat.lt_of_lt_of_le hj hle))
  have high := minimal _ hle
  omega

/-- At the first crossing, delete at most one initial vertex of path zero
and keep a nonempty suffix of the last path. The equation counts the n
internal connectors, excluding the two outer ones and the centre. -/
theorem trim_to_order {p : ℕ → ℕ} {m : ℕ}
    (hn : 0 < n) (two : 2 ≤ p 0) (pos : 0 < p n)
    (below : removed p n + n - 1 < m) (reach : m ≤ removed p (n + 1) + n) :
    ∃ drop keep : ℕ, drop < p 0 ∧ 1 ≤ keep ∧ keep ≤ p n ∧
      (drop = 0 ∨ (drop = 1 ∧ keep = 1)) ∧
      removed p n + keep + n = m + drop := by
  have step : removed p (n + 1) = removed p n + p n := sum_range_succ p n
  by_cases equal : removed p n + n = m
  · exact ⟨1, 1, by omega, by omega, pos, Or.inr ⟨rfl, rfl⟩, by omega⟩
  · exact ⟨0, m - (removed p n + n), by omega, by omega, by omega,
      Or.inl rfl, by omega⟩

section Counting

variable [DecidableEq β] {q : ℕ}

/-- Count forbidden neighbours of z along an ordered path of q+1 vertices.
The hypotheses on N are the local consequences of no endpoint extension
and no reversal extension. The last vertex is allowed to equal the first. -/
theorem endpoint_count {V : Finset β} {N : β → Finset β}
    {u : Fin (q + 1) → β} {z : β}
    (inj : Function.Injective u) (inside : ∀ j, u j ∈ V)
    (hz : z ∈ V) (outside : ∀ j, u j ≠ z)
    (nz : N z ⊆ V) (loopless : z ∉ N z)
    (onPath : ∀ y ∈ N (u (Fin.last q)), ∃ i : Fin q, u i.castSucc = y)
    (noFirst : u 0 ∉ N z)
    (noReverse : ∀ i : Fin q, u i.castSucc ∈ N (u (Fin.last q)) → u i.succ ∉ N z) :
    (N (u (Fin.last q))).card + (N z).card + 2 ≤ V.card := by
  let I : Finset (Fin q) := univ.filter fun i => u i.castSucc ∈ N (u (Fin.last q))
  let S := I.image (fun i => u i.succ)
  have cover : N (u (Fin.last q)) ⊆ I.image (fun i => u i.castSucc) := by
    intro y hy
    obtain ⟨i, rfl⟩ := onPath y hy
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i, hy⟩)
  have hcount : (N (u (Fin.last q))).card ≤ S.card := by
    have hinj : Function.Injective (fun i : Fin q => u i.succ) :=
      inj.comp (Fin.succ_injective q)
    rw [show S.card = I.card from card_image_of_injective _ hinj]
    exact (card_le_card cover).trans card_image_le
  have notFirst : u 0 ∉ S := by
    intro hm
    obtain ⟨i, _, he⟩ := mem_image.mp hm
    exact Fin.succ_ne_zero i (inj he)
  have notZ : z ∉ insert (u 0) S := by
    intro hm
    rcases mem_insert.mp hm with he | he
    · exact outside 0 he.symm
    · obtain ⟨i, _, hi⟩ := mem_image.mp he
      exact outside _ hi
  have coverV : insert z (insert (u 0) S) ∪ N z ⊆ V := by
    refine union_subset (insert_subset hz (insert_subset (inside 0) ?_)) nz
    exact image_subset_iff.mpr fun i _ => inside i.succ
  have disj : Disjoint (insert z (insert (u 0) S)) (N z) := by
    rw [disjoint_left]
    intro a ha han
    rcases mem_insert.mp ha with rfl | h
    · exact loopless han
    rcases mem_insert.mp h with rfl | hs
    · exact noFirst han
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
    exact noReverse i (mem_filter.mp hi).2 han
  have bound := card_le_card coverV
  rw [card_union_of_disjoint disj, card_insert_of_notMem notZ,
    card_insert_of_notMem notFirst] at bound
  omega

/-- A vertex outside the path misses both ends and cannot meet consecutive
vertices. Its neighbours and their successors occupy disjoint positions
other than position zero, even when the path is a singleton. -/
theorem earlier_path_count {u : Fin (q + 1) → β} {Z : Finset β}
    (noFirst : u 0 ∉ Z) (noLast : u (Fin.last q) ∉ Z)
    (noInsert : ∀ i : Fin q, u i.castSucc ∈ Z → u i.succ ∉ Z) :
    (Z ∩ univ.image u).card ≤ q / 2 := by
  let I : Finset (Fin q) := univ.filter fun i => u i.castSucc ∈ Z
  let L := I.image Fin.castSucc
  let R := I.image Fin.succ
  have cover : Z ∩ univ.image u ⊆ I.image (fun i => u i.castSucc) := by
    intro y hy
    obtain ⟨hZ, hu⟩ := mem_inter.mp hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hu
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i, hZ⟩)
    · exact (noLast hZ).elim
  have hcard := (card_le_card cover).trans card_image_le
  have left : ∀ j ∈ L, u j ∈ Z := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp hi).2
  have disj : Disjoint L R := by
    rw [disjoint_left]
    intro j hj hr
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
    exact noInsert i (mem_filter.mp hi).2 (left _ hj)
  have free : (0 : Fin (q + 1)) ∉ L ∪ R := by
    intro hz
    rcases mem_union.mp hz with hl | hr
    · exact noFirst (left _ hl)
    · obtain ⟨i, _, he⟩ := mem_image.mp hr
      exact Fin.succ_ne_zero i he
  have bound := card_le_card (subset_univ (insert (0 : Fin (q + 1)) (L ∪ R)))
  rw [card_insert_of_notMem free, card_union_of_disjoint disj, card_fin,
    show L.card = I.card from card_image_of_injective _ (Fin.castSucc_injective q),
    show R.card = I.card from card_image_of_injective _ (Fin.succ_injective q)] at bound
  omega

/-- Charge neighbours outside the residual vertex set R to earlier paths.
The coverage hypothesis allows overlaps. No additivity of degrees is assumed. -/
theorem earlier_contributions {p : ℕ → ℕ} {P : ℕ → Finset β} {R Z : Finset β} {i : ℕ}
    (cover : ∀ y ∈ Z, y ∈ R ∨ ∃ j < i, y ∈ P j)
    (counts : ∀ j < i, (Z ∩ P j).card ≤ (p j - 1) / 2) :
    Z.card ≤ (Z ∩ R).card + allowance p i := by
  induction i generalizing Z with
  | zero =>
    have hsub : Z ⊆ Z ∩ R := by
      intro y hy
      refine mem_inter.mpr ⟨hy, ?_⟩
      rcases cover y hy with hr | ⟨j, hj, _⟩
      · exact hr
      · omega
    exact (card_le_card hsub).trans (Nat.le_add_right _ _)
  | succ i ih =>
    let M := Z \ P i
    have sub : M ⊆ Z := fun _ ha => (mem_sdiff.mp ha).1
    have mono (T : Finset β) : (M ∩ T).card ≤ (Z ∩ T).card := by
      apply card_le_card
      intro y hy
      exact mem_inter.mpr ⟨sub (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩
    have cov : ∀ y ∈ M, y ∈ R ∨ ∃ j < i, y ∈ P j := by
      intro y hy
      rcases cover y (sub hy) with hr | ⟨j, hj, hjy⟩
      · exact Or.inl hr
      · have hne : j ≠ i := by
          rintro rfl
          exact (mem_sdiff.mp hy).2 hjy
        exact Or.inr ⟨j, by omega, hjy⟩
    have prev := ih cov (fun j hj => (mono (P j)).trans (counts j (Nat.lt_succ_of_lt hj)))
    have hrest := mono R
    have hi := counts i i.lt_succ_self
    have diff : M.card = Z.card - (Z ∩ P i).card := by
      unfold M
      rw [card_sdiff, inter_comm]
    unfold allowance at prev ⊢
    rw [sum_range_succ]
    omega

end Counting

section PathExclusions

variable [DecidableEq β]

private theorem room_without_self {T W : Finset β} {b : β}
    (hb : b ∈ W) (hs : T ⊆ W) (hl : b ∉ T) : T.card + 1 ≤ W.card := by
  have hsub : insert b T ⊆ W := insert_subset hb hs
  simpa only [card_insert_of_notMem hl] using card_le_card hsub

/-- Apply all the counts to a path decomposition specified by its local
exclusions. The type β is B. The residual set V i precedes path i, of
original order q i + 1. Only indices through n are used. The starts s
may already have been trimmed, while all original ends are retained. -/
theorem links_of_path_exclusions {A : Finset α} {D : β → Finset α} {N : β → Finset β}
    {V : ℕ → Finset β} {q : ℕ → ℕ} {u : (i : ℕ) → Fin (q i + 1) → β}
    {s : Fin (n + 1) → β} {ℓ : ℕ}
    (hA : A.card = h) (sub : ∀ b, D b ⊆ A)
    (cap : ∀ b, h ≤ (D b).card + (N b).card) (loopless : ∀ b, b ∉ N b)
    (sizes : ∀ i ≤ n, removed (fun j => q j + 1) i + (V i).card = h)
    (cover : ∀ i ≤ n, ∀ b, b ∈ V i ∨ ∃ j < i, b ∈ univ.image (u j))
    (inj : ∀ i ≤ n, Function.Injective (u i))
    (inside : ∀ i ≤ n, ∀ a, u i a ∈ V i)
    (starts : ∀ i, s i ∈ V i.val)
    (later : ∀ i : Fin n, s i.succ ∈ V i.val ∧ ∀ a, u i.val a ≠ s i.succ)
    (forbid : ∀ i ≤ n, ∀ j < i, ∀ b ∈ V i,
      u j 0 ∉ N b ∧ u j (Fin.last (q j)) ∉ N b ∧
      ∀ a : Fin (q j), u j a.castSucc ∈ N b → u j a.succ ∉ N b)
    (onPath : ∀ i : Fin n, ∀ y ∈ N (u i.val (Fin.last (q i.val))) ∩ V i.val,
      ∃ a : Fin (q i.val), u i.val a.castSucc = y)
    (noReverse : ∀ i : Fin n, ∀ a : Fin (q i.val),
      u i.val a.castSucc ∈ N (u i.val (Fin.last (q i.val))) → u i.val a.succ ∉ N (s i.succ))
    (hn : 0 < n) (two : 1 ≤ q 0) (count : n + 1 ≤ ℓ - 2) (size : h = k + ℓ - 1) :
    Linked A D s (fun i => u i.val (Fin.last (q i.val))) k := by
  let p : ℕ → ℕ := fun j => q j + 1
  let R : ℕ → β → Finset β := fun i b => N b ∩ V i
  have subR (i : ℕ) (b : β) : R i b ⊆ V i := fun _ ha => (mem_inter.mp ha).2
  have noSelf (i : ℕ) (b : β) : b ∉ R i b :=
    fun hb => loopless b (mem_inter.mp hb).1
  have charge (i : ℕ) (hi : i ≤ n) (b : β) (hb : b ∈ V i) :
      (N b).card ≤ (R i b).card + allowance p i := by
    refine earlier_contributions (p := p) (P := fun j => univ.image (u j))
      (R := V i) (Z := N b) (fun y _ => cover i hi y) ?_
    intro j hj
    obtain ⟨left, right, step⟩ := forbid i hi j hj b hb
    simpa only [p, Nat.add_sub_cancel] using earlier_path_count (u := u j) (Z := N b) left right step
  refine links_of_residual_bounds (d := fun b => (N b).card) (p := p)
    (r := fun i b => (R i.val b).card) hA sub cap hn
    (show 2 ≤ q 0 + 1 by omega) (fun j _ => Nat.succ_pos (q j)) ?_ ?_ ?_ ?_ ?_ count size
  · have full (b : β) : b ∈ V 0 := by
      rcases cover 0 (Nat.zero_le n) b with hb | ⟨j, hj, _⟩
      · exact hb
      · omega
    have hfirst := room_without_self (full (s 0))
      (show N (s 0) ⊆ V 0 from fun b _ => full b) (loopless _)
    have total := sizes 0 (Nat.zero_le n)
    change (N (s 0)).card + 1 ≤ h
    omega
  · intro i
    exact charge i.val (Nat.le_of_lt_succ i.isLt) _ (inside _ (Nat.le_of_lt_succ i.isLt) _)
  · intro i
    exact charge i.val (Nat.le_of_lt i.isLt) _ (later i).1
  · intro i
    have hi := Nat.le_of_lt i.isLt
    have hfirst := (forbid (i.val + 1) i.isLt i.val (Nat.lt_succ_self _)
      (s i.succ) (starts i.succ)).1
    have bound := endpoint_count (V := V i.val) (N := R i.val) (u := u i.val)
      (z := s i.succ) (inj i.val hi) (inside i.val hi) (later i).1 (later i).2
      (subR _ _) (noSelf _ _) (onPath i) (fun hm => hfirst (mem_inter.mp hm).1)
      (fun a ha hm => noReverse i a (mem_inter.mp ha).1 (mem_inter.mp hm).1)
    have total : removed p i.val + (V i.val).card = h := sizes _ hi
    change removed p i.val + (R i.val (u i.val (Fin.last (q i.val)))).card +
      (R i.val (s i.succ)).card + 2 ≤ h
    omega
  · have endIn := inside n (Nat.le_refl n) (Fin.last (q n))
    have bound := room_without_self endIn (subR n _) (noSelf n _)
    have total : removed p n + (V n).card = h := sizes _ (Nat.le_refl n)
    change removed p n + (R n (u n (Fin.last (q n)))).card + 1 ≤ h
    omega

end PathExclusions

/-- The one-segment branch also permits two singleton neighbourhoods,
provided they give different choices. -/
theorem single_segment {A : Finset α} {D : β → Finset α} {x y : β}
    (sub : ∀ b, D b ⊆ A) (hx : (D x).Nonempty) (hy : (D y).Nonempty)
    (room : 2 ≤ (D x ∪ D y).card) (budget : 2 + k ≤ A.card) :
    Linked (n := 0) A D (fun _ => x) (fun _ => y) k := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have distinct : ∃ l ∈ D x, ∃ r ∈ D y, l ≠ r := by
    by_cases h : a = b
    · subst b
      have hlt : ({a} : Finset α).card < (D x ∪ D y).card := by
        rw [card_singleton]
        omega
      obtain ⟨z, hz, hout⟩ := exists_mem_notMem_of_card_lt_card hlt
      have hne : z ≠ a := fun he => hout (mem_singleton.mpr he)
      rcases mem_union.mp hz with hleft | hright
      · exact ⟨z, hleft, a, hb, hne⟩
      · exact ⟨a, ha, z, hright, hne.symm⟩
    · exact ⟨a, ha, b, hb, h⟩
  obtain ⟨l, hl, r, hr, hne⟩ := distinct
  let c : Fin 2 → α := Fin.cons l (fun _ : Fin 1 => r)
  have hc : Function.Injective c := by
    refine Fin.cons_injective_of_injective (x₀ := l) (x := fun _ : Fin 1 => r) ?_ ?_
    · rintro ⟨i, he⟩
      exact hne he.symm
    · exact fun i j _ => Subsingleton.elim i j
  have hin : ∀ i, c i ∈ A := by
    rw [Fin.forall_fin_succ]
    simp only [c, Fin.cons_zero, Fin.cons_succ]
    exact ⟨sub x hl, fun _ => sub y hr⟩
  refine ⟨c, hc, hin, ?_, (spare_leaves A c hc hin budget).2⟩
  intro i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  change c (Fin.castSucc (0 : Fin 1)) ∈ D x ∧ c (Fin.succ (0 : Fin 1)) ∈ D y
  simp only [c, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
  exact ⟨hl, hr⟩

/-- Among a finite initial list whose original orders cover the target,
find the first crossing in the short-first-path branch. Choose the exact
trim, allow room for the leaves, and count the two outer connectors and
the centre in the final order. The last available path has index r. -/
theorem choose_segments {p : ℕ → ℕ} {ℓ r : ℕ}
    (hl : 4 ≤ ℓ) (two : 2 ≤ p 0) (edges : 4 ≤ p 0 + p 1)
    (short : p 0 < 2 * ℓ - 3) (pos : ∀ j ≤ r, 0 < p j)
    (cover : 2 * ℓ - 3 ≤ removed p (r + 1)) :
    ∃ n drop keep : ℕ, 0 < n ∧ n ≤ r ∧ n + 1 ≤ ℓ - 2 ∧
      drop < p 0 ∧ 1 ≤ keep ∧ keep ≤ p n ∧
      (drop = 0 ∨ (drop = 1 ∧ keep = 1)) ∧
      removed p n + keep + n + 3 = 2 * ℓ + drop := by
  let P (j : ℕ) := 2 * ℓ - 3 ≤ removed p (j + 1) + j
  have hr : P r := cover.trans (Nat.le_add_right _ r)
  have hex : ∃ j, P j := ⟨r, hr⟩
  let n := Nat.find hex
  have hn : n ≤ r := Nat.find_min' hex hr
  have reach : 2 * ℓ - 3 ≤ removed p (n + 1) + n := Nat.find_spec hex
  have hnpos : 0 < n := by
    by_contra hzero
    have he : n = 0 := by omega
    rw [he, Nat.zero_add, removed, sum_range_one] at reach
    omega
  have minimal : ∀ i ≤ n, removed p i + i - 1 < 2 * ℓ - 3 := by
    intro i hi
    cases i with
    | zero =>
      rw [removed, range_zero, sum_empty]
      omega
    | succ j =>
      have hmiss : ¬P j := Nat.find_min hex (show j < n from hi)
      unfold P at hmiss
      omega
  have count := segment_bound (n := n) hl edges (fun j hj => pos j (by omega)) minimal
  obtain ⟨drop, keep, hd, hk, hu, cases, order⟩ :=
    trim_to_order hnpos two (pos n hn) (minimal n (Nat.le_refl n)) reach
  exact ⟨n, drop, keep, hnpos, hn, count, hd, hk, hu, cases, by omega⟩

section Deletion

variable [DecidableEq β]

/-- Deleting the entire ordered path at each step gives the residual
sizes and the coverage used in the degree estimates. -/
theorem deletion_data {V : ℕ → Finset β} {q : ℕ → ℕ}
    {u : (i : ℕ) → Fin (q i + 1) → β}
    (full : ∀ b, b ∈ V 0) (size : (V 0).card = h)
    (inj : ∀ i < n, Function.Injective (u i))
    (inside : ∀ i < n, ∀ a, u i a ∈ V i)
    (del : ∀ i < n, V (i + 1) = V i \ univ.image (u i)) :
    ∀ i ≤ n, removed (fun j => q j + 1) i + (V i).card = h ∧
      ∀ b, b ∈ V i ∨ ∃ j < i, b ∈ univ.image (u j) := by
  intro i hi
  induction i with
  | zero =>
    exact ⟨by simpa [removed] using size, fun b => Or.inl (full b)⟩
  | succ i ih =>
    obtain ⟨prev, cover⟩ := ih (by omega)
    have hi' : i < n := hi
    have sub : univ.image (u i) ⊆ V i := image_subset_iff.mpr fun a _ => inside i hi' a
    have eq := card_sdiff_add_card_eq_card sub
    rw [← del i hi', card_image_of_injective _ (inj i hi'), card_fin] at eq
    constructor
    · rw [← prev, ← eq]
      simp only [removed, sum_range_succ]
      rw [Nat.add_assoc, Nat.add_comm (q i + 1)]
    · intro b
      rcases cover b with hb | ⟨j, hj, hbj⟩
      · by_cases hon : b ∈ univ.image (u i)
        · exact Or.inr ⟨i, i.lt_succ_self, hon⟩
        · rw [del i hi']
          exact Or.inl (mem_sdiff.mpr ⟨hb, hon⟩)
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hbj⟩

end Deletion

section Chain

variable [DecidableEq β]

/-- In the short-first-path case, start from an ordered deletion sequence
and its local nonextension properties. Select an initial sequence of paths,
choose the first retained position on each, and produce all connectors and
leaves. The order equation counts the centre and both outer connectors.
No adjacency claim about consecutive entries of the input paths is needed
for this selection theorem. -/
theorem select_and_link {A : Finset α} {D : β → Finset α} {N : β → Finset β}
    {V : ℕ → Finset β} {q : ℕ → ℕ} {u : (i : ℕ) → Fin (q i + 1) → β}
    {ℓ r : ℕ}
    (hl : 4 ≤ ℓ) (size : h = k + ℓ - 1) (large : 2 * ℓ - 3 ≤ h)
    (hA : A.card = h) (sub : ∀ b, D b ⊆ A)
    (cap : ∀ b, h ≤ (D b).card + (N b).card) (loopless : ∀ b, b ∉ N b)
    (full : ∀ b, b ∈ V 0) (hB : (V 0).card = h) (exhaust : V (r + 1) = ∅)
    (inj : ∀ i ≤ r, Function.Injective (u i))
    (inside : ∀ i ≤ r, ∀ a, u i a ∈ V i)
    (del : ∀ i ≤ r, V (i + 1) = V i \ univ.image (u i))
    (two : 1 ≤ q 0) (edges : 2 ≤ q 0 + q 1) (short : q 0 + 1 < 2 * ℓ - 3)
    (onPath : ∀ i ≤ r, ∀ y ∈ N (u i (Fin.last (q i))) ∩ V i,
      ∃ a : Fin (q i), u i a.castSucc = y)
    (forbid : ∀ i ≤ r, ∀ b ∈ V (i + 1),
      u i 0 ∉ N b ∧ u i (Fin.last (q i)) ∉ N b ∧
      (∀ a : Fin (q i), u i a.castSucc ∈ N b → u i a.succ ∉ N b) ∧
      (∀ a : Fin (q i), u i a.castSucc ∈ N (u i (Fin.last (q i))) → u i a.succ ∉ N b)) :
    ∃ (n drop keep : ℕ) (a : (i : Fin (n + 1)) → Fin (q i.val + 1)),
      0 < n ∧ n ≤ r ∧ n + 1 ≤ ℓ - 2 ∧
      (a 0).val = drop ∧ (a (Fin.last n)).val + keep = q n + 1 ∧
      (∀ i : Fin (n + 1), i.val ≠ 0 → i.val ≠ n → (a i).val = 0) ∧
      1 ≤ keep ∧ (drop = 0 ∨ (drop = 1 ∧ keep = 1)) ∧
      removed (fun j => q j + 1) n + keep + n + 3 = 2 * ℓ + drop ∧
      Linked A D (fun i => u i.val (a i)) (fun i => u i.val (Fin.last (q i.val))) k := by
  let p := fun j => q j + 1
  have data := deletion_data (n := r + 1) (q := q) (u := u) full hB
    (fun i hi => inj i (Nat.le_of_lt_succ hi))
    (fun i hi => inside i (Nat.le_of_lt_succ hi))
    (fun i hi => del i (Nat.le_of_lt_succ hi))
  have total : removed p (r + 1) + (V (r + 1)).card = h := (data _ (Nat.le_refl _)).1
  rw [exhaust, card_empty, Nat.add_zero] at total
  obtain ⟨n, drop, keep, hn, hr, count, hd, hk, hu, shape, order⟩ :=
    choose_segments (p := p) (r := r) hl (show 2 ≤ q 0 + 1 by omega)
      (show 4 ≤ q 0 + 1 + (q 1 + 1) by omega) short
      (fun j _ => Nat.succ_pos (q j)) (by omega)
  change drop < q 0 + 1 at hd
  change keep ≤ q n + 1 at hu
  let a : (i : Fin (n + 1)) → Fin (q i.val + 1) := fun i =>
    if h0 : i.val = 0 then ⟨drop, by rw [h0]; exact hd⟩
    else if he : i.val = n then ⟨q n + 1 - keep, by rw [he]; omega⟩
    else 0
  refine ⟨n, drop, keep, a, hn, hr, count, ?_, ?_, ?_, hk, shape, order, ?_⟩
  · simp [a]
  · have hne : (Fin.last n).val ≠ 0 := Nat.ne_of_gt hn
    unfold a
    rw [dite_eq_right hne, dite_eq_left (Fin.val_last n)]
    exact Nat.sub_add_cancel hu
  · intro i h0 he
    simp only [a, dite_eq_right h0, dite_eq_right he, Fin.val_zero]
  let s : Fin (n + 1) → β := fun i => u i.val (a i)
  have starts (i : Fin (n + 1)) : s i ∈ V i.val := inside i.val (by omega) (a i)
  have nested (i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j ≤ i) : V i ⊆ V j := by
    induction i with
    | zero =>
      have hj0 : j = 0 := by omega
      subst j
      exact fun _ hb => hb
    | succ i ih =>
      by_cases he : j = i + 1
      · subst j
        exact fun _ hb => hb
      · rw [del i (by omega)]
        exact fun _ hb => ih (by omega) (by omega) (mem_sdiff.mp hb).1
  refine links_of_path_exclusions (V := V) (q := q) (u := u) (s := s) hA sub cap loopless
    (fun i hi => (data i (by omega)).1) (fun i hi => (data i (by omega)).2)
    (fun i hi => inj i (by omega)) (fun i hi => inside i (by omega)) starts ?_ ?_
    (fun i => onPath i.val (by omega)) ?_ hn two count size
  · intro i
    have hs : s i.succ ∈ V (i.val + 1) := starts i.succ
    rw [del i.val (by omega)] at hs
    obtain ⟨hin, hout⟩ := mem_sdiff.mp hs
    exact ⟨hin, fun j he => hout (mem_image.mpr ⟨j, mem_univ j, he⟩)⟩
  · intro i hi j hj b hb
    obtain ⟨left, right, step, _⟩ := forbid j (by omega) b (nested i hi (j + 1) hj hb)
    exact ⟨left, right, step⟩
  · intro i
    exact (forbid i.val (by omega) (s i.succ) (starts i.succ)).2.2.2

end Chain

#print axioms spare_leaves
#print axioms common_neighbours
#print axioms links_of_savings
#print axioms join_saving
#print axioms last_saving
#print axioms join_choices
#print axioms last_choices
#print axioms links_of_residual_bounds
#print axioms segment_bound
#print axioms trim_to_order
#print axioms endpoint_count
#print axioms earlier_path_count
#print axioms earlier_contributions
#print axioms links_of_path_exclusions
#print axioms single_segment
#print axioms choose_segments
#print axioms deletion_data
#print axioms select_and_link

end PendantLinks
