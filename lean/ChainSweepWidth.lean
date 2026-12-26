import ChainSweepCycles

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace ChainSweep.Config
variable {k : ℕ} [NeZero k] {V : Type} [LinearOrder V] (F : Config k V)

/-- Consecutive vertices of the restricted chain, in order. -/
def Succ (X : Finset V) (u v : V) :=
  u ∈ X ∧ v ∈ X ∧ F.chain u = F.chain v ∧ u < v ∧
    ¬ ∃ z ∈ X, F.chain z = F.chain u ∧ u < z ∧ z < v

def Neighbor (X : Finset V) (u v : V) := F.Succ X u v ∨ F.Succ X v u

/-- Last predecessor and first successor in the order of pair i. -/
def Bounds (X : Finset V) (i : Fin k) (v a b : V) :=
  a ∈ X ∧ F.chain a = i ∧ Precedes F.π i a v ∧
  (∀ x ∈ X, F.chain x = i → Precedes F.π i x v → x ≤ a) ∧
  b ∈ X ∧ F.chain b = i ∧ Precedes F.π i v b ∧
  (∀ x ∈ X, F.chain x = i → Precedes F.π i v x → b ≤ x)

def Satisfied (X Q : Finset V) (v : V) :=
  (∀ u, F.Neighbor X v u → u ∈ Q) ∧
  ∀ i, i ≠ F.chain v → ∀ a b, F.Bounds X i v a b →
    (a = b ∧ a ∈ Q) ∨
    ∃ u ∈ Q, ∃ w ∈ Q, F.chain u = i ∧ a ≤ u ∧ F.Succ X u w ∧ w ≤ b

def held (X Q : Finset V) : Finset V := by
  classical
  exact Q.filter fun v => ¬ F.Satisfied X Q v

/-- Definition 5.4 as a bound on all prefixes of a single processing order. -/
def WidthAtMost (X : Finset V) (w : ℕ) :=
  ∃ l : List V, l.Nodup ∧ l.toFinset = X ∧
    ∀ n : ℕ, (F.held X (l.take n).toFinset).card ≤ w

theorem WidthAtMost.weaken {F : Config k V} {X : Finset V} {w v : ℕ}
    (h : F.WidthAtMost X w) (le : w ≤ v) : F.WidthAtMost X v := by
  obtain ⟨l, nd, hl, b⟩ := h
  exact ⟨l, nd, hl, fun n => (b n).trans le⟩

/-- Witnesses depend on the ambient subconfiguration. Their geometric construction
is supplied externally, with the four consequences in WidthInputs below. -/
def boundary (wit : Finset V → V → Finset V) (X S : Finset V) : Finset V := by
  classical
  exact (S.biUnion (wit X) \ S) ∪
    S.filter fun v => ∃ u, F.Neighbor X v u ∧ u ∉ S

/-- A partial ordered partition. Each step appends exactly the new vertices S ∖ Q.
Equal consecutive prefixes are harmless and can be deleted. -/
inductive Series (wit : Finset V → V → Finset V) (X : Finset V) (s w : ℕ) :
    Finset V → Prop where
  | start : Series wit X s w ∅
  | step {Q S} (prev : Series wit X s w Q) (inc : Q ⊆ S) (sub : S ⊆ X)
      (piece : F.WidthAtMost (S \ Q) w) (cut : (F.boundary wit X S).card ≤ s) :
      Series wit X s w S

def ball (X : Finset V) (o : V) (c : ℝ) := X.filter fun v => F.d o v < c

/-- Coordinates of equal-tag points are contained in the same half-open interval
of length R/64. The reference coordinate is 0, including a redundant constant axis. -/
def Grid (B : Finset V) (R : ℝ) (a : V → Fin k → ℤ) :=
  ∃ θ : Fin k → ℝ, ∀ x ∈ B, ∀ i,
    θ i + (a x i : ℝ) * (R/64) ≤ F.p i 0 x ∧
    F.p i 0 x < θ i + (a x i : ℝ) * (R/64) + R/64

def Saturated (B S : Finset V) (a : V → Fin k → ℤ) :=
  ∀ x ∈ S, ∀ y ∈ B, a x = a y → y ∈ S

def sphereCost (k : ℕ) := 32 * (k + 1) ^ 4

def gridCost (k : ℕ) := 256 * (12 * k ^ 5)

def increment (k : ℕ) := 6144 * k ^ 5 + 64 * (k + 1) ^ 4

/-- External results. The grid estimate is Lemma 9.5 at Δ = 4R and h = R/64.
Only the existence of a witness system meeting these bounds is needed. -/
structure WidthInputs (wit : Finset V → V → Finset V) : Prop where
  sortable : ∀ X, F.Sortable X → F.WidthAtMost X (4*k)
  serial : ∀ X s w, F.Series wit X s w X → F.WidthAtMost X (w + 2*s)
  sphere : ∀ (X : Finset V) (o : V) (R : ℝ), 0 < R → ∃ c : ℝ, R < c ∧ c < 2*R ∧
    (F.boundary wit X (F.ball X o c)).card ≤ sphereCost k
  grid : ∀ (B : Finset V) (R : ℝ), 0 < R → (∀ x ∈ B, ∀ y ∈ B, F.d x y ≤ 4*R) →
    ∃ a, F.Grid B R a ∧ ∃ W : Finset V, W.card ≤ gridCost k ∧
      ∀ S ⊆ B, Saturated B S a → F.boundary wit B S ⊆ W

variable {F} {B X : Finset V} {a : V → Fin k → ℤ} {R : ℝ}
variable {wit : Finset V → V → Finset V}

theorem Grid.small (g : F.Grid B R a) {x y : V} (hx : x ∈ B) (hy : y ∈ B)
    (eq : a x = a y) : 32 * F.d x y < R := by
  obtain ⟨θ, hg⟩ := g
  obtain ⟨i, j, h⟩ := F.d_attained x y
  have xi := (hg x hx i).1
  have yi := (hg y hy i).2
  have xj := (hg x hx j).2
  have yj := (hg y hy j).1
  rw [eq] at xi xj
  unfold p at xi yi xj yj h
  linarith only [xi, yi, xj, yj, h]

theorem ball_sub (F : Config k V) (X : Finset V) (o : V) (r : ℝ) : F.ball X o r ⊆ X :=
  Finset.filter_subset _ _

theorem mem_ball {o x : V} {r : ℝ} : x ∈ F.ball X o r ↔ x ∈ X ∧ F.d o x < r :=
  Finset.mem_filter

theorem ball_diameter {o : V} {r : ℝ} (hr : r < 2*R) (h : B ⊆ F.ball X o r) :
    ∀ x ∈ B, ∀ y ∈ B, F.d x y ≤ 4*R := by
  intro x hx y hy
  have tri := F.d_triangle x o y
  rw [F.d_comm x o] at tri
  linarith only [tri, (mem_ball.mp (h hx)).2, (mem_ball.mp (h hy)).2, hr]

/-- Apply serial processing in a block, after ordering its occupied grid tags.
The interface used here is computed in B itself. -/
theorem WidthInputs.block (laws : F.WidthInputs wit) (hR : 0 < R)
    (bd : ∀ x ∈ B, ∀ y ∈ B, F.d x y ≤ 4*R) {w : ℕ}
    (small : ∀ Y ⊆ B, (∀ x ∈ Y, ∀ y ∈ Y, 32 * F.d x y < R) → F.WidthAtMost Y w) :
    F.WidthAtMost B (w + 2 * gridCost k) := by
  classical
  obtain ⟨tag, g, W, cost, cut⟩ := laws.grid B R hR bd
  let part := fun I : Finset (Fin k → ℤ) => B.filter fun x => tag x ∈ I
  have build : ∀ I, F.Series wit B (gridCost k) w (part I) := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      have he : part ∅ = ∅ := by simp [part]
      rw [he]
      exact .start
    | @insert i I _ ih =>
      have sub : part (insert i I) ⊆ B := Finset.filter_subset _ _
      have inc : part I ⊆ part (insert i I) := by
        intro x hx
        obtain ⟨hB, ht⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hB, Finset.mem_insert_of_mem ht⟩
      have sat : Saturated B (part (insert i I)) tag := by
        intro x hx y hy eq
        have hxTag : tag x ∈ insert i I := (Finset.mem_filter.mp hx).2
        rw [eq] at hxTag
        exact Finset.mem_filter.mpr ⟨hy, hxTag⟩
      refine .step ih inc sub ?_ ((Finset.card_le_card (cut _ sub sat)).trans cost)
      have diff : part (insert i I) \ part I ⊆ B :=
        fun _ hx => sub (Finset.mem_sdiff.mp hx).1
      have label : ∀ x ∈ part (insert i I) \ part I, tag x = i := by
        intro x hx
        obtain ⟨hnew, hold⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨hb, ht⟩ := Finset.mem_filter.mp hnew
        exact (Finset.mem_insert.mp ht).resolve_right
          (fun old => hold (Finset.mem_filter.mpr ⟨hb, old⟩))
      exact small _ diff (fun x hx y hy =>
        g.small (diff hx) (diff hy) ((label x hx).trans (label y hy).symm))
  have whole : part (B.image tag) = B := by
    ext x
    exact ⟨fun h => (Finset.mem_filter.mp h).1,
      fun h => Finset.mem_filter.mpr ⟨h, Finset.mem_image_of_mem _ h⟩⟩
  have total := build (B.image tag)
  rw [whole] at total
  exact laws.serial B _ _ total

end ChainSweep.Config

#print axioms ChainSweep.Config.WidthAtMost.weaken
#print axioms ChainSweep.Config.Grid.small
#print axioms ChainSweep.Config.WidthInputs.block
