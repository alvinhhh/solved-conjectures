import FreshGame
import CaptureEvents

noncomputable section
open Finset
namespace ThreeCenters.Fresh

/-- Evaluate the fresh proposal on the population after this insertion. -/
def respond (m e : ℕ) (V : Crowd) (C : Panel) (v : Person) (D : Panel) :=
  ((∀ y, ¬ fresh m e C V v y) ∧ D = C) ∨
  (∃ y, fresh m e C V v y ∧ CaptureEvents.choose (cost m) (e+3) V (insert y C) D)

inductive Defeat (m e N : ℕ) (A : ℝ) : Crowd → Panel → Prop where
  | bad {V C} (h : blocked m e A C V) : Defeat m e N A V C
  | add {V C v} (hp : legal m e N v) (hn : v ∉ V)
      (all : ∀ D, respond m e (insert v V) C v D → Defeat m e N A (insert v V) D) :
      Defeat m e N A V C

theorem Loss.defeat {m e N : ℕ} {A : ℝ} {V : Crowd} {C : Panel}
    (h : Loss m e N A V C) : Defeat m e N A V C := by
  induction h with
  | bad b => exact .bad b
  | quiet hp hn none _ ih =>
    refine .add hp hn ?_
    rintro D (⟨_, rfl⟩|⟨y, hy, _⟩)
    · exact ih
    · exact (none y hy).elim
  | force hp hn only same _ _ _ ih =>
    refine .add hp hn ?_
    rintro D (⟨none, _⟩|⟨z, hz, step⟩)
    · exact (none _ ((only _).mpr rfl)).elim
    · rw [(only z).mp hz] at step
      apply ih D step.1 step.2.1
      rw [same]
      exact CaptureEvents.fresh_choice step

/-- The policy can choose a fresh witness, a deletion rule and all ties
anew at every insertion. The initial panel is arbitrary. -/

theorem fresh_trigger (k : ℕ) (hk : 3 ≤ k) (A : ℝ) (hA : 1 ≤ A) :
    ∃ m e N : ℕ, 0 < m ∧ e+3 = k ∧
      Set.Finite {v : Person | legal m e N v} ∧
      (∀ y, allowed m e y → legal m e N (y,0)) ∧
      (∀ v w, legal m e N v → legal m e N w → (dist m v w = 0 ↔ v = w)) ∧
      (∀ v w, dist m v w = dist m w v) ∧
      (∀ v w u, legal m e N v → legal m e N w → legal m e N u →
        dist m v u ≤ dist m v w + dist m w u) ∧
      (seeds e).card = k ∧ (∀ v ∈ seeds e, legal m e N v) ∧ panel m e (initial e) ∧
      ∀ C, panel m e C → Defeat m e N A (seeds e) C := by
  obtain ⟨m,e,N,hm,he,hf,hy,hd,hs,ht,hk',hv,hc,p⟩ := fresh_exact k hk A hA
  exact ⟨m,e,N,hm,he,hf,hy,hd,hs,ht,hk',hv,hc,fun C h => (p C h).defeat⟩

end ThreeCenters.Fresh

#print axioms ThreeCenters.Fresh.respond
#print axioms ThreeCenters.Fresh.Defeat
#print axioms ThreeCenters.Fresh.Loss.defeat
#print axioms ThreeCenters.Fresh.fresh_trigger
