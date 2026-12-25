import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card

/-!
# Perfect committee paths on an axis

A single swap on the side containing the first difference respects the
lesser count on every interval. Applying this observation from either
end gives a path of minimum length.
-/
namespace CommitteeLine
open Finset

variable {C : Type*} [LinearOrder C]

def Interval (I : Finset C) : Prop :=
  ∀ x ∈ I, ∀ z ∈ I, ∀ y, x ≤ y → y ≤ z → y ∈ I

def Between (A B W : Finset C) : Prop :=
  ∀ I, Interval I → min (A ∩ I).card (B ∩ I).card ≤ (W ∩ I).card

def Adjacent (A B : Finset C) : Prop :=
  (A \ B).card = 1 ∧ (B \ A).card = 1

/-- A finite path through good committees with exactly the displayed length.
The reversal constructor reverses the same edges. -/
inductive Path (good : Finset C → Prop) : Finset C → Finset C → ℕ → Prop
  | stay {A} : good A → Path good A A 0
  | step {A B D t} : good A → Adjacent A B → Path good B D t → Path good A D (t+1)
  | reverse {A B t} : Path good A B t → Path good B A t

def Perfect (good : Finset C → Prop) (k : ℕ) : Prop :=
  ∀ A B : Finset C, A.card = k → B.card = k → good A → good B →
    Path (fun W => W.card = k ∧ good W) A B (A \ B).card

private theorem triangle (A B D : Finset C) :
    (A \ D).card ≤ (A \ B).card + (B \ D).card := by
  refine le_trans (card_le_card ?_) (card_union_le (A \ B) (B \ D))
  intro x hx
  obtain ⟨ha, hd⟩ := mem_sdiff.mp hx
  by_cases hb : x ∈ B
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hb, hd⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨ha, hb⟩)

theorem Path.lower {good : Finset C → Prop} {A B : Finset C} {t : ℕ}
    (p : Path good A B t) : (A \ B).card ≤ t ∧ (B \ A).card ≤ t := by
  induction p with
  | stay _ => simp
  | @step A B D t _ e _ ih =>
    have u := triangle A B D
    have v := triangle D B A
    unfold Adjacent at e
    omega
  | reverse _ ih => exact ih.symm

private theorem balance {A B : Finset C} (h : A.card = B.card) :
    (A \ B).card = (B \ A).card := by
  rw [card_sdiff, card_sdiff, h, inter_comm]

theorem first_exchange {A B : Finset C} {x y : C}
    (hx : x ∈ A \ B) (hy : y ∈ B \ A) (hxy : x ≤ y)
    (hfirst : ∀ z ∈ B \ A, y ≤ z) :
    let W := insert y (A.erase x)
    W.card = A.card ∧ Adjacent A W ∧ (W \ B).card + 1 = (A \ B).card ∧ Between A B W := by
  obtain ⟨xa, xb⟩ := mem_sdiff.mp hx
  obtain ⟨yb, ya⟩ := mem_sdiff.mp hy
  have ne : x ≠ y := by rintro rfl; exact ya xa
  have ye : y ∉ A.erase x := fun h => ya (mem_erase.mp h).2
  let W := insert y (A.erase x)
  have wc : W.card = A.card := by
    unfold W
    rw [card_insert_of_notMem ye, card_erase_add_one xa]
  have aw : A \ W = {x} := by
    ext z
    simp only [W, mem_sdiff, mem_insert, mem_erase, mem_singleton]
    grind
  have wb : W \ B = (A \ B).erase x := by
    ext z
    simp only [W, mem_sdiff, mem_insert, mem_erase]
    grind
  refine ⟨wc, ⟨?_, ?_⟩, ?_, ?_⟩
  · change (A \ W).card = 1
    rw [aw, card_singleton]
  · change (W \ A).card = 1
    rw [balance wc, aw, card_singleton]
  · change (W \ B).card + 1 = _
    rw [wb, card_erase_add_one hx]
  intro I hi
  change min (A ∩ I).card (B ∩ I).card ≤ (W ∩ I).card
  by_cases xi : x ∈ I
  · by_cases yi : y ∈ I
    · have eq : W ∩ I = insert y ((A ∩ I).erase x) := by
        ext z
        simp only [W, mem_inter, mem_insert, mem_erase]
        grind
      have yy : y ∉ (A ∩ I).erase x := fun h => ya (mem_inter.mp (mem_erase.mp h).2).1
      rw [eq, card_insert_of_notMem yy, card_erase_add_one (mem_inter.mpr ⟨xa, xi⟩)]
      exact min_le_left _ _
    · refine le_trans (min_le_right _ _) (card_le_card ?_)
      intro z hz
      obtain ⟨zb, zi⟩ := mem_inter.mp hz
      have za : z ∈ A := by
        by_contra h
        exact yi (hi x xi z zi y hxy (hfirst z (mem_sdiff.mpr ⟨zb, h⟩)))
      have zx : z ≠ x := by rintro rfl; exact xb zb
      exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨zx, za⟩), zi⟩
  · refine le_trans (min_le_left _ _) (card_le_card ?_)
    intro z hz
    obtain ⟨za, zi⟩ := mem_inter.mp hz
    have zx : z ≠ x := by rintro rfl; exact xi zi
    exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨zx, za⟩), zi⟩

def Preserved (good : Finset C → Prop) : Prop :=
  ∀ A B W, good A → good B → Between A B W → good W

theorem perfect_of_preserved {good : Finset C → Prop} (h : Preserved good) (k : ℕ) :
    Perfect good k := by
  suffices bridge : ∀ t, ∀ A B : Finset C, A.card = k → B.card = k →
      good A → good B → (A \ B).card = t →
        Path (fun W => W.card = k ∧ good W) A B t from
    fun A B ha hb pa pb => bridge _ A B ha hb pa pb rfl
  intro t
  induction t with
  | zero =>
    intro A B ha hb pa _ d
    have sub : A ⊆ B := by
      by_contra hn
      have := card_pos.mpr (sdiff_nonempty.mpr hn)
      omega
    have eq := eq_of_subset_of_card_le sub (show B.card ≤ A.card by omega)
    subst B
    exact .stay ⟨ha, pa⟩
  | succ t ih =>
    have extend : ∀ (A B : Finset C), A.card = k → B.card = k → good A → good B →
        (A \ B).card = t+1 → ∀ x ∈ A \ B, ∀ y ∈ B \ A, x ≤ y →
        (∀ z ∈ B \ A, y ≤ z) → Path (fun W => W.card = k ∧ good W) A B (t+1) := by
      intro A B ha hb pa pb d x hx y hy hxy first
      obtain ⟨wc, adj, dist, bet⟩ := first_exchange hx hy hxy first
      exact .step ⟨ha, pa⟩ adj (ih _ B (wc.trans ha) hb (h A B _ pa pb bet) pb
        (Nat.add_right_cancel (dist.trans d)))
    intro A B ha hb pa pb d
    have r := (balance (ha.trans hb.symm)).symm.trans d
    have u : (A \ B).Nonempty := card_pos.mp (by omega)
    have v : (B \ A).Nonempty := card_pos.mp (by omega)
    rcases le_total ((A \ B).min' u) ((B \ A).min' v) with l|l
    · exact extend A B ha hb pa pb d _ (min'_mem _ u) _ (min'_mem _ v) l (min'_le _)
    · exact .reverse (extend B A hb ha pb pa r _ (min'_mem _ v) _ (min'_mem _ u) l (min'_le _))

theorem interval_paths (A B : Finset C) (k : ℕ) (ha : A.card = k) (hb : B.card = k) :
    Path (fun W => W.card = k ∧ Between A B W) A B (A \ B).card := by
  have h : Preserved (Between A B) := by
    intro U T W hu ht hw I hi
    exact (le_min (hu I hi) (ht I hi)).trans (hw I hi)
  exact perfect_of_preserved h k A B ha hb (fun _ _ => min_le_left _ _) (fun _ _ => min_le_right _ _)

theorem Preserved.both {f g : Finset C → Prop} (hf : Preserved f) (hg : Preserved g) :
    Preserved (fun W => f W ∧ g W) :=
  fun A B W a b h => ⟨hf A B W a.1 b.1 h, hg A B W a.2 b.2 h⟩

variable {V : Type*} [Fintype V] [Fintype C]

/-- Smaller numbers rank higher. For strict rankings use positions 1 through m. -/
def SinglePeaked (p : V → C → ℕ) : Prop :=
  ∀ i x y z, x ≤ y → y ≤ z → p i y ≤ max (p i x) (p i z)

def Large (k l : ℕ) (S : Finset V) : Prop :=
  S.Nonempty ∧ l * Fintype.card V ≤ S.card * k

def Cover (p : V → C → ℕ) (S : Finset V) (b : V → ℕ) : Finset C :=
  S.biUnion (fun i => univ.filter (fun x => p i x ≤ b i))

omit [Fintype V] in
private theorem covers {p : V → C → ℕ} {S : Finset V} {b : V → ℕ} {x : C} :
    x ∈ Cover p S b ↔ ∃ i ∈ S, p i x ≤ b i := by
  simp [Cover]

omit [Fintype V] in
theorem cover_interval {p : V → C → ℕ} (sp : SinglePeaked p) {S : Finset V} {b : V → ℕ}
    {c : C} (common : ∀ i ∈ S, p i c ≤ b i) : Interval (Cover p S b) := by
  intro x hx z hz y xy yz
  apply covers.mpr
  rcases le_total y c with yc|cy
  · obtain ⟨i, hi, h⟩ := covers.mp hx
    exact ⟨i, hi, (sp i x y c xy yc).trans (max_le h (common i hi))⟩
  · obtain ⟨i, hi, h⟩ := covers.mp hz
    exact ⟨i, hi, (sp i c y z cy yz).trans (max_le (common i hi) h)⟩

/-- Every quota-sized group has a member who ranks some winner at least as
highly as the challenger. For elected challengers this is automatic. -/
def Stable (p : V → C → ℕ) (k : ℕ) (W : Finset C) : Prop :=
  ∀ S, Large k 1 S → ∀ c, ∃ i ∈ S, ∃ w ∈ W, p i w ≤ p i c

def PSC (p : V → C → ℕ) (k : ℕ) (W : Finset C) : Prop :=
  ∀ l, 1 ≤ l → l ≤ k → ∀ S, Large k l S → ∀ T : Finset C,
    (∀ i ∈ S, ∀ x ∈ T, ∀ y ∉ T, p i x < p i y) → min l T.card ≤ (W ∩ T).card

/-- Rank-PJR when cap = k, rank-JR when cap = 1. A cohesive group
has l distinct common names, without a restriction on their election. -/
def Representation (p : V → C → ℕ) (k cap : ℕ) (W : Finset C) : Prop :=
  ∀ l, 1 ≤ l → l ≤ cap → ∀ S, Large k l S → ∀ r, 1 ≤ r → r ≤ Fintype.card C →
    ∀ T : Finset C, T.card = l → (∀ i ∈ S, ∀ c ∈ T, p i c ≤ r) →
      l ≤ (W ∩ Cover p S (fun _ => r)).card

variable {p : V → C → ℕ}

omit [Fintype V] in
private theorem meets {W : Finset C} {S : Finset V} {c : C} :
    (∃ i ∈ S, ∃ w ∈ W, p i w ≤ p i c) ↔ 1 ≤ (W ∩ Cover p S (fun i => p i c)).card := by
  change _ ↔ 0 < _
  rw [card_pos]
  constructor
  · rintro ⟨i, hi, w, hw, h⟩
    exact ⟨w, mem_inter.mpr ⟨hw, covers.mpr ⟨i, hi, h⟩⟩⟩
  · rintro ⟨w, hw⟩
    obtain ⟨h, h'⟩ := mem_inter.mp hw
    obtain ⟨i, hi, h''⟩ := covers.mp h'
    exact ⟨i, hi, w, h, h''⟩

theorem local_preserved (sp : SinglePeaked p) (k : ℕ) : Preserved (Stable p k) := by
  intro A B W pa pb bet S hs c
  apply meets.mpr
  exact (le_min (meets.mp (pa S hs c)) (meets.mp (pb S hs c))).trans
    (bet _ (cover_interval sp (c := c) (fun _ _ => le_rfl)))

omit [Fintype C] in
theorem psc_preserved (sp : SinglePeaked p) (k : ℕ) : Preserved (PSC p k) := by
  intro A B W pa pb bet l hl hk S hs T h
  refine (le_min (pa l hl hk S hs T h) (pb l hl hk S hs T h)).trans (bet T ?_)
  intro x hx z hz y xy yz
  obtain ⟨i, hi⟩ := hs.1
  by_contra hy
  exact (not_lt_of_ge (sp i x y z xy yz))
    (max_lt (h i hi x hx y hy) (h i hi z hz y hy))

theorem representation_preserved (sp : SinglePeaked p) (k cap : ℕ) :
    Preserved (Representation p k cap) := by
  intro A B W pa pb bet l hl hk S hs r hr hm T ht h
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < T.card by omega)
  exact (le_min (pa l hl hk S hs r hr hm T ht h) (pb l hl hk S hs r hr hm T ht h)).trans
    (bet _ (cover_interval sp (c := c) (fun i hi => h i hi c hc)))

theorem stable_paths (sp : SinglePeaked p) (k : ℕ) : Perfect (Stable p k) k :=
  perfect_of_preserved (local_preserved sp k) k

omit [Fintype C] in
theorem solid_paths (sp : SinglePeaked p) (k : ℕ) : Perfect (PSC p k) k :=
  perfect_of_preserved (psc_preserved sp k) k

theorem jr_paths (sp : SinglePeaked p) (k : ℕ) : Perfect (Representation p k 1) k :=
  perfect_of_preserved (representation_preserved sp k 1) k

theorem pjr_paths (sp : SinglePeaked p) (k : ℕ) : Perfect (Representation p k k) k :=
  perfect_of_preserved (representation_preserved sp k k) k

theorem joint_paths (sp : SinglePeaked p) (k : ℕ) :
    Perfect (fun W => Stable p k W ∧ PSC p k W ∧ Representation p k k W) k :=
  perfect_of_preserved ((local_preserved sp k).both
    ((psc_preserved sp k).both (representation_preserved sp k k))) k

end CommitteeLine

#print axioms CommitteeLine.Interval
#print axioms CommitteeLine.Between
#print axioms CommitteeLine.Adjacent
#print axioms CommitteeLine.Path
#print axioms CommitteeLine.Perfect
#print axioms CommitteeLine.Path.lower
#print axioms CommitteeLine.first_exchange
#print axioms CommitteeLine.Preserved
#print axioms CommitteeLine.perfect_of_preserved
#print axioms CommitteeLine.interval_paths
#print axioms CommitteeLine.Preserved.both
#print axioms CommitteeLine.SinglePeaked
#print axioms CommitteeLine.Large
#print axioms CommitteeLine.Cover
#print axioms CommitteeLine.cover_interval
#print axioms CommitteeLine.Stable
#print axioms CommitteeLine.PSC
#print axioms CommitteeLine.Representation
#print axioms CommitteeLine.local_preserved
#print axioms CommitteeLine.psc_preserved
#print axioms CommitteeLine.representation_preserved
#print axioms CommitteeLine.stable_paths
#print axioms CommitteeLine.solid_paths
#print axioms CommitteeLine.jr_paths
#print axioms CommitteeLine.pjr_paths
#print axioms CommitteeLine.joint_paths
