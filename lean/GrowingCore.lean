import ClusterStrategy

/-! A sparse group has fewer than twice the base quota in its enlarged
ball. Records are disjoint supports. The packing for the current base
quota is separate from the fixed packings used throughout the stream. -/
noncomputable section
namespace MovingCenters.Incremental
open Finset
open scoped Classical

variable {X : Type*} {D : Dist X} {M : Set X} {B : Balls D M}
  {N C E G P Q T A : Finset X} {U V : Finset (Finset X)} {x z : X} {h b q k e i : ℕ}


def Tight (B : Balls D M) : Prop :=
  ∀ G, G.Nonempty → ∀ z ∈ M, ∀ R : ℝ, 0 ≤ R →
    (∀ i ∈ G, D.d z i ≤ R) → B.radius G ≤ 10001/10000 * R

def Meets (G P : Finset X) := ∃ i ∈ G, i ∈ P

theorem Meets.rev (a : Meets G P) : Meets P G := by
  obtain ⟨i,h,h'⟩ := a
  exact ⟨i,h',h⟩

theorem Meets.distance (a : Meets G P) (B : Balls D M) :
    D.d (B.site G) (B.site P) ≤ B.radius G + B.radius P := by
  obtain ⟨i,hi,hp⟩ := a
  exact (D.tri _ i _).trans (add_le_add (B.bound G i hi)
    ((D.symm _ _).trans_le (B.bound P i hp)))

def Within (B : Balls D M) (C G : Finset X) (t : ℝ) :=
  ∃ c ∈ C, D.d (B.site G) c ≤ t * B.radius G

structure Separate (N : Finset X) (b : ℕ) (U : Finset (Finset X)) : Prop where
  sub : ∀ A ∈ U, A ⊆ N
  size : ∀ A ∈ U, b ≤ A.card
  apart : ∀ A ∈ U, ∀ T ∈ U, A ≠ T → ¬ Meets A T

theorem Separate.shrink (a : Separate N b U) (sub : V ⊆ U) : Separate N b V :=
  ⟨fun _ h => a.sub _ (sub h),fun _ h => a.size _ (sub h),
    fun _ h _ l => a.apart _ (sub h) _ (sub l)⟩

def Sparse (B : Balls D M) (N : Finset X) (b : ℕ) (G : Finset X) :=
  ∀ A : Finset X, A ⊆ N → 2*b ≤ A.card →
    (∀ i ∈ A, D.d (B.site G) i ≤ 27/5 * B.radius G) → False

theorem Sparse.before (a : Sparse B N b G) (sub : A ⊆ N) : Sparse B A b G :=
  fun _ s => a _ (s.trans sub)

theorem Sparse.overlap (a : Sparse B N b G)
    (s : T ⊆ N) (t : P ⊆ N) (ht : b ≤ T.card) (hp : b ≤ P.card)
    (u : D.d (B.site G) (B.site T) + B.radius T ≤ 27/5 * B.radius G)
    (v : D.d (B.site G) (B.site P) + B.radius P ≤ 27/5 * B.radius G) : Meets T P := by
  by_contra no
  have dis : Disjoint T P := disjoint_left.mpr (fun _ h l => no ⟨_,h,l⟩)
  apply a (T ∪ P) (union_subset s t) (by rw [card_union_of_disjoint dis]; omega)
  intro i hi
  rcases mem_union.mp hi with h|h
  · exact (D.tri _ (B.site T) _).trans ((add_le_add le_rfl (B.bound _ _ h)).trans u)
  · exact (D.tri _ (B.site P) _).trans ((add_le_add le_rfl (B.bound _ _ h)).trans v)

theorem Sparse.touch (a : Sparse B N b G) (s : G ⊆ N) (hg : b ≤ G.card)
    (t : P ⊆ N) (hp : b ≤ P.card) (hne : G.Nonempty)
    (v : D.d (B.site G) (B.site P) + B.radius P ≤ 27/5 * B.radius G) : Meets G P := by
  have self : Meets G G := hne.imp (fun _ hi => ⟨hi,hi⟩)
  exact a.overlap s t hg hp (by linarith only [self.distance B,B.nonneg G]) v

structure Proxy (B : Balls D M) (G T : Finset X) : Prop where
  meet : Meets G T
  rad : B.radius T ≤ 6/5 * B.radius G

def Trail (B : Balls D M) (G T : Finset X) :=
  ∃ x ∈ G, D.d x (B.site T) + 77/5 * B.radius T ≤ 542/25 * B.radius G

def CoverSmall (B : Balls D M) (N : Finset X) (b h : ℕ) (U : Finset (Finset X)) :=
  ∀ G : Finset X, G ⊆ N → h ≤ G.card → Sparse B N b G → ∃ T ∈ U, Proxy B G T

structure Layer (B : Balls D M) (N : Finset X) (q : ℕ) (U : Finset (Finset X)) : Prop where
  pack : Separate N q U
  small : CoverSmall B N q q U
  reach : ∀ G : Finset X, G ⊆ N → q ≤ G.card → ∃ T ∈ U, Trail B G T

structure Shift (B : Balls D M) (P T : Finset X) : Prop where
  meet : Meets P T
  drop : 6/5 * B.radius T < B.radius P

theorem Shift.closer (a : Shift B P T) (z : X) {r : ℝ} (hr : 11 ≤ r) :
    D.d z (B.site T) + r * B.radius T ≤ D.d z (B.site P) + r * B.radius P := by
  have lo : B.radius T ≤ B.radius P := by linarith only [a.drop,B.nonneg T]
  have m := mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr hr)
  linarith only [m,D.tri z (B.site P) (B.site T),a.meet.distance B,a.drop]

/-- Old records not retained have a direct successor. A new candidate
is either kept or directly blocked by a record meeting its support. -/
structure Update (B : Balls D M) (N : Finset X) (x : X) (q : ℕ)
    (U V : Finset (Finset X)) : Prop where
  stay : ∀ P ∈ U, P ∈ V ∨ ∃ T ∈ V, Shift B P T
  new : ∀ T ∈ V, T ∈ U ∨ x ∈ T
  birth : ∀ G : Finset X, G ⊆ insert x N → q ≤ G.card → x ∈ G →
    ∃ P : Finset X, x ∈ P ∧ B.radius P ≤ B.radius G ∧ ∃ T ∈ V, Proxy B P T

end MovingCenters.Incremental

#print axioms MovingCenters.Incremental.Tight
#print axioms MovingCenters.Incremental.Meets
#print axioms MovingCenters.Incremental.Meets.rev
#print axioms MovingCenters.Incremental.Meets.distance
#print axioms MovingCenters.Incremental.Within
#print axioms MovingCenters.Incremental.Separate
#print axioms MovingCenters.Incremental.Separate.shrink
#print axioms MovingCenters.Incremental.Sparse
#print axioms MovingCenters.Incremental.Sparse.before
#print axioms MovingCenters.Incremental.Sparse.overlap
#print axioms MovingCenters.Incremental.Sparse.touch
#print axioms MovingCenters.Incremental.Proxy
#print axioms MovingCenters.Incremental.Trail
#print axioms MovingCenters.Incremental.CoverSmall
#print axioms MovingCenters.Incremental.Layer
#print axioms MovingCenters.Incremental.Shift
#print axioms MovingCenters.Incremental.Shift.closer
#print axioms MovingCenters.Incremental.Update
