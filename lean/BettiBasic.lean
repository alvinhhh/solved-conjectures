import Init

/-! A numerical semigroup on four generators, its factorizations and its Betti graph. -/
namespace BettiGap

structure Vec where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

def value (g z : Vec) : Nat := g.a*z.a + g.b*z.b + g.c*z.c + g.d*z.d

def generated (g : Vec) (x : Nat) : Prop := ∃ z, value g z = x

def Numerical (g : Vec) : Prop :=
  generated g 0 ∧
  (∀ x y : Nat, generated g x → generated g y → generated g (x+y)) ∧
  (∃ N, ∀ x ≥ N, generated g x)

/-- Each generator has just its unit-vector factorization. -/
def Minimal (g : Vec) : Prop :=
  0 < g.a ∧ g.a < g.b ∧ g.b < g.c ∧ g.c < g.d ∧
    (∀ z, value g z = g.a → z = ⟨1,0,0,0⟩) ∧
    (∀ z, value g z = g.b → z = ⟨0,1,0,0⟩) ∧
    (∀ z, value g z = g.c → z = ⟨0,0,1,0⟩) ∧
    (∀ z, value g z = g.d → z = ⟨0,0,0,1⟩)

def common (x y : Vec) : Vec :=
  ⟨min x.a y.a, min x.b y.b, min x.c y.c, min x.d y.d⟩

def residual (x y : Vec) : Vec :=
  ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩

def shares (x y : Vec) : Prop := common x y ≠ ⟨0,0,0,0⟩

/-- Undirected paths. Every endpoint in the path has the prescribed value. -/
inductive Path (g : Vec) (x : Nat) (E : Vec → Vec → Prop) : Vec → Vec → Prop
  | same {u} : value g u = x → Path g x E u u
  | link {u v} : value g u = x → value g v = x → E u v → Path g x E u v
  | flip {u v} : Path g x E u v → Path g x E v u
  | join {u v w} : Path g x E u v → Path g x E v w → Path g x E u w

def Connected (g : Vec) (x : Nat) (E : Vec → Vec → Prop) : Prop :=
  ∀ u v, value g u = x → value g v = x → Path g x E u v

def Betti (g : Vec) (x : Nat) : Prop :=
  generated g x ∧ ¬ Connected g x shares

theorem path_cut {g : Vec} {x : Nat} {E : Vec → Vec → Prop} {u v : Vec}
    (P : Vec → Prop)
    (h : ∀ i j, value g i = x → value g j = x → E i j → (P i ↔ P j))
    (p : Path g x E u v) : P u ↔ P v := by
  induction p with
  | same _ => exact Iff.rfl
  | link hi hj he => exact h _ _ hi hj he
  | flip _ ih => exact ih.symm
  | join _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def gens : Vec := ⟨4,6,7,9⟩
def A : Vec := ⟨0,3,0,0⟩
def B : Vec := ⟨3,1,0,0⟩
def C : Vec := ⟨1,0,2,0⟩
def D : Vec := ⟨0,0,0,2⟩

theorem numerical : Numerical gens := by
  refine ⟨⟨⟨0,0,0,0⟩, rfl⟩, ?_, 6, ?_⟩
  · rintro x y ⟨v, rfl⟩ ⟨z, rfl⟩
    refine ⟨⟨v.a+z.a,v.b+z.b,v.c+z.c,v.d+z.d⟩, ?_⟩
    simp only [value, gens]
    omega
  · intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx
      rcases (by omega : x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ 10 ≤ x) with
          rfl|rfl|rfl|rfl|h
      · exact ⟨⟨0,1,0,0⟩, rfl⟩
      · exact ⟨⟨0,0,1,0⟩, rfl⟩
      · exact ⟨⟨2,0,0,0⟩, rfl⟩
      · exact ⟨⟨0,0,0,1⟩, rfl⟩
      · obtain ⟨z, hz⟩ := ih (x-4) (by omega) (by omega)
        refine ⟨⟨z.a+1,z.b,z.c,z.d⟩, ?_⟩
        simp only [value, gens] at hz ⊢
        omega

theorem minimal : Minimal gens := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  all_goals
    rintro ⟨a,b,c,d⟩ h
    simp only [value, gens, Vec.mk.injEq] at h ⊢
    rcases (by omega : d = 0 ∨ d = 1) with rfl|rfl <;>
      rcases (by omega : c = 0 ∨ c = 1) with rfl|rfl <;>
      rcases (by omega : b = 0 ∨ b = 1) with rfl|rfl <;> omega

theorem fiber (u : Vec) : value gens u = 18 ↔ u = A ∨ u = B ∨ u = C ∨ u = D := by
  constructor
  · rcases u with ⟨a,b,c,d⟩
    simp only [value, gens, A, B, C, D, Vec.mk.injEq]
    intro h
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl|rfl|rfl <;>
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl|rfl|rfl <;>
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl|rfl|rfl|rfl <;> omega
  · rintro (rfl|rfl|rfl|rfl) <;> rfl

theorem betti : Betti gens 18 := by
  refine ⟨⟨A, rfl⟩, ?_⟩
  intro hc
  have hcut : ∀ u v, value gens u = 18 → value gens v = 18 →
      shares u v → (u = D ↔ v = D) := by
    intro u v hu hv
    rcases (fiber u).mp hu with rfl|rfl|rfl|rfl <;>
      rcases (fiber v).mp hv with rfl|rfl|rfl|rfl <;>
      unfold shares <;> decide
  have he := (path_cut (· = D) hcut (hc D A rfl rfl)).mp rfl
  exact (by decide : A ≠ D) he

/-- A chain of three edges that visits all four vertices proves connectivity. -/
theorem via_chain {E : Vec → Vec → Prop} (hab : E A B) (hbc : E B C)
    (hd : E A D ∨ E C D) : Connected gens 18 E := by
  have ha : Path gens 18 E A B := .link rfl rfl hab
  have hc : Path gens 18 E C B := .flip (.link rfl rfl hbc)
  have hv : ∀ v, value gens v = 18 → Path gens 18 E v B := by
    intro v hv
    rcases (fiber v).mp hv with rfl|rfl|rfl|rfl
    · exact ha
    · exact .same rfl
    · exact hc
    · rcases hd with h|h
      · exact .join (.flip (.link rfl rfl h)) ha
      · exact .join (.flip (.link rfl rfl h)) hc
  exact fun u v hu hv' => .join (hv u hu) (.flip (hv v hv'))

end BettiGap
