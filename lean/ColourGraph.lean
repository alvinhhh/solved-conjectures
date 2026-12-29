import ColourRoute
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
A surjection from a set of labelled copies to the base vertices specifies
a positive clique blowup. Two distinct copies conflict if they are in the
same fibre or lie over adjacent vertices.
-/

namespace ColourPatch

variable {V U C : Type}

def Independent (G : SimpleGraph V) (t : Finset V) : Prop :=
  ∀ u ∈ t, ∀ v ∈ t, ¬ G.Adj u v

def Proper (G : SimpleGraph V) (p : U → V) (f : U → C) : Prop :=
  ∀ x y, f x = f y → (p x = p y → x = y) ∧ ¬ G.Adj (p x) (p y)

def Spare (g : U → C) : Prop :=
  ∃ i : C, ∀ x, g x ≠ i

def Move (G : SimpleGraph V) (p : U → V) (f g : U → C) : Prop :=
  Proper G p f ∧ Proper G p g ∧ ∃ x, f x ≠ g x ∧ ∀ y, y ≠ x → f y = g y

abbrev Walk (G : SimpleGraph V) (p : U → V) (f g : U → C) :=
  Relation.ReflTransGen (Move G p) f g

/-- A palette above the chromatic number admits a proper colouring that
omits one of its colours. Connectivity is required between arbitrary endpoints. -/
def Connected (G : SimpleGraph V) (p : U → V) (C : Type) : Prop :=
  (∃ g : U → C, Proper G p g ∧ Spare g) →
    ∀ f g : U → C, Proper G p f → Proper G p g → Walk G p f g

def Recolourable (G : SimpleGraph V) : Prop :=
  ∀ (U C : Type) [Fintype U] [Fintype C] (p : U → V), Function.Surjective p →
    Connected G p C

def Test [DecidableEq V] (G : SimpleGraph V) (B : ℕ) : Prop :=
  ∀ (U C : Type) [Fintype U] [Fintype C] (p : U → V), Function.Surjective p →
    Fintype.card C ≤ B → (∀ v, Fintype.card {x // p x = v} < B) → Connected G p C

variable [DecidableEq V] [Fintype U] [DecidableEq C]

def uses (p : U → V) (f : U → C) (i : C) : Finset V :=
  (Finset.univ.filter fun x => f x = i).image p

theorem mem_uses {p : U → V} {f : U → C} {i : C} {v : V} :
    v ∈ uses p f i ↔ ∃ x, f x = i ∧ p x = v := by
  simp [uses]

theorem uses_independent {G : SimpleGraph V} {p : U → V} {f : U → C}
    (hf : Proper G p f) (i : C) : Independent G (uses p f i) := by
  intro u hu v hv
  obtain ⟨x,hx,rfl⟩ := mem_uses.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_uses.mp hv
  exact (hf x y (hx.trans hy.symm)).2

theorem covers_uses {p : U → V} (hp : Function.Surjective p)
    [Fintype C] (f : U → C) : covers Finset.univ (uses p f) := by
  intro v
  obtain ⟨x, rfl⟩ := hp v
  exact ⟨f x, Finset.mem_univ _, mem_uses.mpr ⟨x, rfl, rfl⟩⟩

theorem spare_uses {p : U → V} {g : U → C} (h : Spare g) : ∃ i, uses p g i = ∅ := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro v hv
  obtain ⟨x, hx, _⟩ := mem_uses.mp hv
  exact hi x hx

end ColourPatch
