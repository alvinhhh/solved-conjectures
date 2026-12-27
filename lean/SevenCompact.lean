import SevenBlockTime
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid

/-! Attainment on a bounded graph of the remaining-time equations. -/
namespace SevenCoupons
noncomputable section
open Finset

abbrev ClockState := Law × Value

def clockBox : Set ClockState :=
  Set.Icc ((fun _ => 0), (fun _ => 0)) ((fun _ => 1), (fun _ => 297/100))

theorem clock_coord (s : Region) : Continuous (fun z : ClockState => z.2 s) :=
  (continuous_apply s).comp continuous_snd

theorem prob_coord (x : Triple) : Continuous (fun z : ClockState => z.1 x) :=
  (continuous_apply x).comp continuous_fst

theorem clock_closed : IsClosed {z : ClockState | Clock z.1 z.2} := by
  have he : {z : ClockState | Clock z.1 z.2} =
      {z | ∀ x, 0 ≤ z.1 x} ∩ {z | ∑ x, z.1 x = 1} ∩
      {z | z.2 ∅ = 0} ∩ {z | ∀ s, loss z.1 z.2 s = indicator s} := by
    ext z
    exact ⟨fun h => ⟨⟨⟨h.valid.nonneg,h.valid.total⟩,h.empty⟩,h.recurs⟩,
      fun h => ⟨⟨h.1.1.1,h.1.1.2⟩,h.1.2,h.2⟩⟩
  rw [he]
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le continuous_const (prob_coord x)
  · exact isClosed_eq (continuous_finsetSum (univ : Finset Triple) fun x _ => prob_coord x) continuous_const
  · exact isClosed_eq (clock_coord ∅) continuous_const
  · rw [Set.ofPred_forall]
    refine isClosed_iInter fun s => ?_
    have ht : Continuous (fun z : ClockState => transit z.1 z.2 s) := by
      unfold transit avg
      apply continuous_finsetSum
      intro x _
      exact (prob_coord x).mul (clock_coord (s ∩ x.val))
    exact isClosed_eq ((clock_coord s).sub ht) continuous_const

theorem inside_box (p : Law) (R : Value) (h : Clock p R) (hr : R univ ≤ 297/100) :
    (p,R) ∈ clockBox := by
  refine ⟨⟨h.valid.nonneg,clock_nonneg p R h⟩,⟨?_,?_⟩⟩
  · intro x
    exact (single_le_sum (fun y _ => h.valid.nonneg y) (mem_univ x)).trans_eq h.valid.total
  · intro s
    exact (clock_mono p R h (subset_univ s)).trans hr

def sampleTriple : Triple := ⟨{0,1,2},by decide⟩

theorem minimum_clock :
    ∃ (p : Law) (R : Value), Clock p R ∧ R univ ≤ 297/100 ∧ Best R := by
  have hc : IsCompact (clockBox ∩ {z : ClockState | Clock z.1 z.2}) :=
    isCompact_Icc.inter_right clock_closed
  have hn : (clockBox ∩ {z : ClockState | Clock z.1 z.2}).Nonempty := by
    obtain ⟨R,h,he⟩ := family_clock sampleTriple (49/100) (by norm_num) (by norm_num)
    exact ⟨(_,R),inside_box _ _ h (he.trans_le reference_mean.le),h⟩
  obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn hn (clock_coord univ).continuousOn
  have hr : z.2 univ ≤ 297/100 := hz.1.2.2 univ
  refine ⟨z.1,z.2,hz.2,hr,best_of_clocks _ ?_⟩
  intro p W h
  rcases le_total (W univ) (297/100) with hw | hw
  · exact hmin (show (p,W) ∈ clockBox ∩ {z : ClockState | Clock z.1 z.2} from
      ⟨inside_box p W h hw,h⟩)
  · exact hr.trans hw

end
end SevenCoupons
