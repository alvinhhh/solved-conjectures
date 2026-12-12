import GridBase

namespace Grid
open scoped Classical
noncomputable section
variable {n w h : ℕ}

/-- Each coordinate takes each of the n possible ranks exactly once. -/
def PointSet (n : ℕ) := {S : Set (Fin n × Fin n) //
  Function.Bijective (fun z : S => z.val.1) ∧ Function.Bijective (fun z : S => z.val.2)}

def xOrder (S : PointSet n) : S.val ≃ Fin n := Equiv.ofBijective _ S.property.1
def yOrder (S : PointSet n) : S.val ≃ Fin n := Equiv.ofBijective _ S.property.2

def normalize (S : PointSet n) : Points n := (xOrder S).symm.trans (yOrder S)

@[simp] lemma normalize_x (S : PointSet n) (z : S.val) :
    normalize S (xOrder S z) = yOrder S z := by
  simp [normalize]

lemma mem_iff (S : PointSet n) (x y : Fin n) : (x,y) ∈ S.val ↔ normalize S x = y := by
  constructor
  · intro h
    exact normalize_x S ⟨(x,y),h⟩
  · intro e
    let z := (xOrder S).symm x
    have hz : z.val = (x,y) := Prod.ext ((xOrder S).apply_symm_apply x) e
    exact hz ▸ z.property

def graph (p : Points n) : PointSet n := by
  let S : Set (Fin n × Fin n) := {z | p z.1 = z.2}
  have hx : Function.Bijective (fun z : S => z.val.1) := by
    constructor
    · intro z u h
      exact Subtype.ext (Prod.ext h
        ((show p z.val.1 = z.val.2 from z.property).symm.trans
          ((congrArg p h).trans u.property)))
    · exact fun x => ⟨⟨(x,p x),rfl⟩,rfl⟩
  have hy : (fun z : S => z.val.2) = fun z : S => p z.val.1 :=
    funext fun z => Eq.symm z.property
  refine ⟨S,hx,?_⟩
  rw [hy]
  exact p.bijective.comp hx

def pointEquiv (n : ℕ) : PointSet n ≃ Points n where
  toFun := normalize
  invFun := graph
  left_inv S := by
    apply Subtype.ext
    apply Set.ext
    rintro ⟨x,y⟩
    exact (mem_iff S x y).symm
  right_inv p := by
    apply Equiv.ext
    intro x
    exact (mem_iff (graph p) x (p x)).mp rfl

instance (n : ℕ) : Fintype (PointSet n) := Fintype.ofEquiv _ (pointEquiv n).symm

abbrev PointLayout (w h : ℕ) (S : PointSet n) := (Fin w × Fin h) ≃ S.val
def PointStable {S : PointSet n} (B : PointLayout w h S) : Prop :=
  (∀ r, StrictMono (fun c => (B (c,r)).val.1)) ∧
  (∀ c, StrictMono (fun r => (B (c,r)).val.2))

def pointCount (w h : ℕ) (S : PointSet n) :=
  Fintype.card {B : PointLayout w h S // PointStable (S := S) B}
def PointMaximal (w h : ℕ) (S : PointSet n) :=
  ∀ T : PointSet n, pointCount w h T ≤ pointCount w h S

theorem pointCount_eq (w h : ℕ) (S : PointSet n) :
    pointCount w h S = count w h (normalize S) := by
  let e : PointLayout w h S ≃ Layout w h n :=
    (Equiv.refl _).equivCongr (xOrder S)
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv e
  intro B
  change PointStable (S := S) B ↔
    (∀ r, StrictMono (fun c => xOrder S (B (c,r)))) ∧
    (∀ c, StrictMono (fun r => normalize S (xOrder S (B (c,r)))))
  simp only [normalize_x]
  rfl

theorem pointMaximal_iff (w h : ℕ) (S : PointSet n) :
    PointMaximal w h S ↔ Maximal w h (normalize S) := by
  constructor
  · intro m p
    obtain ⟨T,rfl⟩ := (pointEquiv n).surjective p
    have t := m T
    rw [pointCount_eq, pointCount_eq] at t
    exact t
  · intro m T
    rw [pointCount_eq, pointCount_eq]
    exact m _
end
end Grid
