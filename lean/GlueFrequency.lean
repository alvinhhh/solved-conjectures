import GlueCriterion
import GlueRatios

/-!
For two fixed numerical semigroups, count the ordered gluing parameters
x and y in the positive square x,y < N. The two limiting proportions are
determined by the extreme atoms, the maximum gaps, and the two densities.
-/
open Filter Topology
noncomputable section
namespace Gluing

variable {A B : AddSubmonoid ℕ} {D E a b c d : ℕ}

open Classical in
def proportion (A B : AddSubmonoid ℕ) (D E a b c d : ℕ) : ℝ :=
  if max D E = 0 then 1
  else if Condition A B D E then H ((d : ℝ)/a) - H ((c : ℝ)/b)
  else 0

def pairClass (A B : AddSubmonoid ℕ) (P : AddSubmonoid ℕ → Prop) (x y : ℕ) : Prop :=
  Valid A B x y ∧ P (glue A B x y)

def frequency (A B : AddSubmonoid ℕ) (P : AddSubmonoid ℕ → Prop) (N : ℕ) : ℝ :=
  count (pairClass A B P) N / count (Valid A B) N

theorem region_rate (ea : Extremes A a b) (eb : Extremes B c d) (D E : ℕ) :
    Tendsto (rate (Region A B D E a b c d)) atTop (𝓝 (proportion A B D E a b c d)) := by
  by_cases hz : max D E = 0
  · have eq : Region A B D E a b c d = allPoints := by
      funext x y
      simp only [Region, hz, true_or, allPoints]
    rw [eq, proportion, ite_eq_left hz]
    exact rate_all
  by_cases hc : Condition A B D E
  · have eq : Region A B D E a b c d = (fun x y => c*x ≤ b*y ∧ a*y ≤ d*x) := by
      funext x y
      simp [Region, hz, hc]
    rw [eq, proportion, ite_eq_right hz, ite_eq_left hc]
    exact gluing_wedge_frequency a b c d ea.1.1 (ea.2.2 _ ea.2.1).1 (eb.2.2 _ eb.2.1).1
  · have eq : Region A B D E a b c d = (fun _ _ => False) := by
      funext x y
      simp [Region, hz, hc]
    rw [eq, proportion, ite_eq_right hz, ite_eq_right hc]
    exact rate_none

theorem valid_rate (hA : Cof A) (hB : Cof B) :
    Tendsto (rate (Valid A B)) atTop (𝓝 1) := by
  obtain ⟨a, b, ea⟩ := hA.extr
  obtain ⟨c, d, eb⟩ := hB.extr
  obtain ⟨K, hk⟩ := large_valid hA hB ea eb
  apply rate_transfer (K := K) (c := c) (d := d) ea.1.1 ea.2.1.1 _ rate_all
  intro x hx y hy _ _ hxy
  exact ⟨fun _ => trivial, fun _ => hk x hx y hy hxy⟩

theorem bland_rate (hA : Cof A) (hB : Cof B) (ea : Extremes A a b)
    (eb : Extremes B c d) (ha : Sharp A D) (hb : Sharp B E) :
    Tendsto (rate (pairClass A B Bland)) atTop (𝓝 (proportion A B D E a b c d)) := by
  obtain ⟨K, hk⟩ := large_region hA hB ea eb ha hb
  exact rate_transfer ea.1.1 ea.2.1.1 hk (region_rate ea eb D E)

theorem tasty_rate (hA : Cof A) (hB : Cof B) (ea : Extremes A a b)
    (eb : Extremes B c d) (ha : Sharp A D) (hb : Sharp B E) :
    Tendsto (rate (pairClass A B Tasty)) atTop (𝓝 (1 - proportion A B D E a b c d)) := by
  have he : pairClass A B Tasty = (fun x y => Valid A B x y ∧ ¬ Bland (glue A B x y)) := by
    funext x y
    apply propext
    exact and_congr_right fun hv => hv.tasty hA hB
  have h := (valid_rate hA hB).sub (bland_rate hA hB ea eb ha hb)
  apply h.congr'
  refine Eventually.of_forall ?_
  intro n
  rw [he]
  change count (Valid A B) n / total (n-1) -
    count (fun x y => Valid A B x y ∧ Bland (glue A B x y)) n / total (n-1) =
    count (fun x y => Valid A B x y ∧ ¬ Bland (glue A B x y)) n / total (n-1)
  rw [count_compl (Valid A B) (fun x y => Bland (glue A B x y)), sub_div]

/-- The formula holds for any choices satisfying the definitions of the
least and greatest atoms and the maximum gaps. -/
theorem gluing_limits (hA : Cof A) (hB : Cof B) (ea : Extremes A a b)
    (eb : Extremes B c d) (ha : Sharp A D) (hb : Sharp B E) :
    Tendsto (frequency A B Bland) atTop (𝓝 (proportion A B D E a b c d)) ∧
    Tendsto (frequency A B Tasty) atTop (𝓝 (1 - proportion A B D E a b c d)) :=
  ⟨count_ratio (bland_rate hA hB ea eb ha hb) (valid_rate hA hB),
   count_ratio (tasty_rate hA hB ea eb ha hb) (valid_rate hA hB)⟩

/-- No assumptions on the fixed factors beyond being cofinite additive
submonoids of ℕ. In particular, the free factors are included. -/
theorem gluing_frequency (hA : Cof A) (hB : Cof B) :
    ∃ a b c d D E, Extremes A a b ∧ Extremes B c d ∧ Sharp A D ∧ Sharp B E ∧
      Tendsto (frequency A B Bland) atTop (𝓝 (proportion A B D E a b c d)) ∧
      Tendsto (frequency A B Tasty) atTop (𝓝 (1 - proportion A B D E a b c d)) := by
  obtain ⟨a, b, ea⟩ := hA.extr
  obtain ⟨c, d, eb⟩ := hB.extr
  obtain ⟨D, ha⟩ := hA.sharp
  obtain ⟨E, hb⟩ := hB.sharp
  exact ⟨a,b,c,d,D,E,ea,eb,ha,hb,gluing_limits hA hB ea eb ha hb⟩

#print axioms Gluing.gluing_limits
#print axioms Gluing.gluing_frequency
end Gluing
end
