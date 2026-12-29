import SharedLower
import SharedBuild
import SharedWitness
import SharedBudget
import SharedCentral
import SharedRate

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace OrderCover
open Filter Finset

/-- The two path conventions use the same vertices and legal edges. -/
def Admissible {d : ℕ} (strict : Bool) (E : Finset (Edge (A d))) : Prop :=
  Complete E ∧ (strict = true → ∀ S, ∀ x ∉ S, SimpleServes E S x)

def Sizes (strict : Bool) (d : ℕ) : Set ℕ :=
  {m | ∃ E : Finset (Edge (A d)), Admissible strict E ∧ E.card = m}

/-- We only use this minimum in dimensions where an admissible graph exists. -/
def minimumEdges (strict : Bool) (d : ℕ) := sInf (Sizes strict d)

theorem graph_with_budget {d r : ℕ} (hr : r + 3 ≤ d) :
    ∃ E : Finset (Edge (A d)), Complete E ∧ (∀ S, ∀ x ∉ S, SimpleServes E S x) ∧
      2 * E.card ≤ cost2 d r :=
  build hr witness

theorem minimum_bounds (strict : Bool) (d : ℕ) (hd : 5 ≤ d) :
    IsLeast (Sizes strict d) (minimumEdges strict d) ∧
    L d ≤ minimumEdges strict d ∧
    minimumEdges strict d ≤ L d + 2^(d-1) + (2*Nat.log 2 d+2)*M d := by
  obtain ⟨hr, -, hcost⟩ := budget_log d hd central_scale central_mono
  obtain ⟨G, cg, sg, sz⟩ := graph_with_budget hr
  have hg : G.card ∈ Sizes strict d := ⟨G, ⟨cg, fun _ => sg⟩, rfl⟩
  have least : IsLeast (Sizes strict d) (minimumEdges strict d) :=
    ⟨Nat.sInf_mem ⟨_, hg⟩, fun _ hm => Nat.sInf_le hm⟩
  obtain ⟨E, he, eq⟩ := least.1
  have up := least.2 hg
  refine ⟨least, eq ▸ lower he.1, ?_⟩
  omega

/-- Becker, Gómez-Brandón, Navarro and Prezza, Open problem 3.
The minimum has the proposed leading term, even for simple paths. -/
theorem order_graphs (strict : Bool) :
    (∀ d : ℕ, 5 ≤ d → IsLeast (Sizes strict d) (minimumEdges strict d) ∧
      L d ≤ minimumEdges strict d ∧
      ((minimumEdges strict d : ℝ) - L d)*Real.sqrt d ≤ 30 * L d ∧
      ((minimumEdges strict d : ℝ) - L d - 2^(d-1))*Real.sqrt d ≤
        10*((Nat.log 2 d : ℝ)+1)*2^d) ∧
    Tendsto (fun d => (minimumEdges strict d : ℝ) / L d) atTop (nhds 1) := by
  have est := ratio_rate (minimumEdges strict) (fun d hd =>
    ⟨Nat.log 2 d, rfl, (budget_log d hd central_scale central_mono).2.1,
      (minimum_bounds strict d hd).2⟩) central_lower central_upper central_mono central_pos
  exact ⟨fun d hd => ⟨(minimum_bounds strict d hd).1, (minimum_bounds strict d hd).2.1,
    est.1 d hd⟩, est.2⟩

end OrderCover
