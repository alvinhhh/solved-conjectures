import CatalanPairs
import CatalanTransport

/-! Bijections of all three pairs of avoidance classes, refined by
ordered run lengths and arbitrary functions of descent bottoms for 102/201. -/
namespace CatalanReturn
open List

def moveRuns (s : Bool) (v : Word) : Word :=
  if v = [] then [] else
    let z := parseRuns v
    expand (readCode (!s) (getCode s z.1)) z.2

theorem moveRuns_empty (s : Bool) : moveRuns s [] = [] := rfl

theorem moveRuns_on {s : Bool} {v : Word} {b : Bundle} {z : LevelCode}
    (h : Runs (readCode s z) b v) :
    moveRuns s v = expand (readCode (!s) z) b := by
  have hn : v ≠ [] := fun he => (read_good s z).2.2.2 (h.isEmpty.mpr he)
  simp only [moveRuns, hn, ite_false, h.parsed, code_read]

theorem moveRuns_witness (s : Bool) {v : Word} (hc : Cat v) (ha : Avoid (pattern s) v)
    (hn : v ≠ []) : ∃ z b, Runs (readCode s z) b v ∧
      Runs (readCode (!s) z) b (moveRuns s v) ∧ v.Perm (moveRuns s v) := by
  obtain ⟨w,b,h⟩ := runs_exist v
  have hg := h.good hc ha hn
  refine ⟨getCode s w,b,?_⟩
  have hr : Runs (readCode s (getCode s w)) b v := by rw [read_code hg]; exact h
  rw [moveRuns_on hr]
  exact ⟨hr, hr.transport (read_good _ _).2.1 (read_perm _ _ _)⟩

theorem moveRuns_spec {s : Bool} {v : Word} (hc : Cat v) (ha : Avoid (pattern s) v) :
    Cat (moveRuns s v) ∧ Avoid (pattern (!s)) (moveRuns s v) ∧
    v.Perm (moveRuns s v) ∧ (parseRuns (moveRuns s v)).2 = (parseRuns v).2 ∧
    (∀ f, stat f (moveRuns s v) = stat f v) ∧ moveRuns (!s) (moveRuns s v) = v := by
  by_cases he : v=[]
  · subst v
    exact ⟨cat_nil,avoid_nil _,Perm.refl _,rfl,fun _ => rfl,rfl⟩
  obtain ⟨z,b,h,h',hp⟩ := moveRuns_witness s hc ha he
  have hg := read_good (!s) z
  refine ⟨h'.cat.mpr hg.1, (h'.avoid _).mpr hg.2.2.1, hp, ?_, ?_, ?_⟩
  · rw [h'.parsed, h.parsed]
  · intro f
    rw [h'.stat_eq, h.stat_eq,(read_stats (!s) s z).2.2]
  · rw [moveRuns_on h',Bool.not_not]
    exact h.expanded

def map102201 := moveRuns false
def map201102 := moveRuns true

def runFiberMap (s : Bool) (n d : ℕ) (v : AvoidFiber (pattern s) n d) :
    AvoidFiber (pattern (!s)) n d :=
  let h := moveRuns_spec v.property.1 v.property.2.1
  ⟨moveRuns s v.val, h.1, h.2.1, h.2.2.1.length_eq.symm.trans v.property.2.2.1,
    (h.2.2.2.2.1 (fun _ => 1)).trans v.property.2.2.2⟩

def equiv102201 (n d : ℕ) : AvoidFiber .p102 n d ≃ AvoidFiber .p201 n d where
  toFun := runFiberMap false n d
  invFun := runFiberMap true n d
  left_inv := fun v => Subtype.ext ((moveRuns_spec (s := false) v.property.1
    v.property.2.1).2.2.2.2.2)
  right_inv := fun v => Subtype.ext ((moveRuns_spec (s := true) v.property.1
    v.property.2.1).2.2.2.2.2)

theorem descent_bijections (n d : ℕ) :
    Nonempty (AvoidFiber .p101 n d ≃ AvoidFiber .p120 n d) ∧
    Nonempty (AvoidFiber .p001 n d ≃ AvoidFiber .p012 n d) ∧
    Nonempty (AvoidFiber .p102 n d ≃ AvoidFiber .p201 n d) :=
  ⟨⟨equiv101120 n d⟩,⟨equiv001012 n d⟩,⟨equiv102201 n d⟩⟩

end CatalanReturn
