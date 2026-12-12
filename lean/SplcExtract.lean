import SplcCount
import SplcPadding

/-! The rational decoders only read the funding reports. Their guarantees
are conditional on proximity to one qualifying pair, which can be real. -/
namespace ThresholdMarket.Game

variable {V C : Type} [Fintype V] [DecidableEq V] (g : Game V)

def clipReport (y : Node V → ℚ) (i : V) := max 0 (min (y (.inl i)) 1)

theorem sparse_report {x : Good (Node V) g.Arc × Unit → ℝ}
    {p : Person (Node V) g.Arc × Unit → Good (Node V) g.Arc × Unit → ℝ}
    (h : (g.network.realized Unit).Accepts (sparseError (Node V) g.Arc) x p)
    (y : Node V → ℚ) (hy : ∀ v, |(y v : ℝ) - x (X v,())| ≤ 1/100) :
    g.Solves (fun v => (clipReport y v : ℝ)) := by
  rw [sparse_cast] at h
  have hr := (reduction g.network).2
  have hd := (hr.2 _ hr.1.le le_rfl _ _ (g.network.single h)).2
  simpa only [clipReport,Rat.cast_max,Rat.cast_min,Rat.cast_zero,Rat.cast_one] using
    g.pullback (hd (fun v => y v) hy)

variable [Fintype C]

def meanReport (e : ℚ) (y : Node V → C → ℚ) (i : V) :=
  let a := repairFactor (Node V) g.Arc (Fintype.card C) e
  max 0 (min (a * ((∑ l, y (.inl i) l) / (Fintype.card C : ℚ))) 1)

variable [Nonempty C]

theorem replicated_report {e : ℚ} (he : 0 < e)
    (hm : repetitions (Node V) g.Arc e ≤ Fintype.card C)
    {x : Good (Node V) g.Arc × C → ℝ}
    {p : Person (Node V) g.Arc × C → Good (Node V) g.Arc × C → ℝ}
    (h : (g.network.realized C).Accepts e x p)
    (y : Node V → C → ℚ) (hy : ∀ v l, |(y v l : ℝ) - x (X v,l)| ≤ 1/100) :
    g.Solves (fun v => (g.meanReport e y v : ℝ)) := by
  have hd := (g.network.replicated h).decode (Rat.cast_nonneg.mpr he.le)
    (repetitions_bound Fintype.card_pos hm)
  have ht := hd.2.2 (fun v l => y v l) hy
  simpa only [meanReport,Rat.cast_max,Rat.cast_min,Rat.cast_zero,Rat.cast_one,
    Rat.cast_mul,Rat.cast_div,Rat.cast_sum,Rat.cast_natCast,factor_cast] using g.pullback ht

end ThresholdMarket.Game

#print axioms ThresholdMarket.Game.clipReport
#print axioms ThresholdMarket.Game.sparse_report
#print axioms ThresholdMarket.Game.meanReport
#print axioms ThresholdMarket.Game.replicated_report
