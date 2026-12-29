import CatalanCount
import CatalanPaths
import CatalanPairs

/-! The path attached to a 120-avoider records, height by height, the
content and the descent bottoms of its 101-avoiding partner. -/
namespace CatalanPeaks
open List CatalanReturn

def census (w : Word) (i : ℕ) : ℕ × ℕ := (w.count i, bottoms w i)

def runData (p : Mountains) : Mountains :=
  p.map fun e => (e.1, if e.2 < e.1 then 1 else 0)

def observe (p : Mountains) (i : ℕ) := (runData p)[i]?.getD (0,0)

theorem runData_close (x : PeakCode) :
    runData (close x) =
      (x.1.map fun e => (e.1 + 1 + e.2, if e.2 = 0 then 0 else 1)) ++ [(x.2+1,0)] := by
  simp [runData,close,Function.comp_def]
  constructor
  · intro a b _
    cases b <;> simp
  · omega

theorem observe_blank (x : PeakCode) (i : ℕ) :
    observe (close (grow none x)) i = ((observe (close x) i).1 + delta i 0,
      (observe (close x) i).2) := by
  rcases x with ⟨_ | ⟨⟨t,h⟩,l⟩,s⟩ <;> cases i <;>
    simp [observe,runData_close,grow,delta]
  omega

theorem observe_new (x : PeakCode) (h : ℕ) :
    observe (close (grow (some h) x)) 0 = (h+1, if h = 0 then 0 else 1) ∧
    ∀ i, observe (close (grow (some h) x)) (i+1) = observe (close x) i := by
  rcases x with ⟨l,s⟩
  simp [observe,runData_close,grow,Nat.add_comm 1 h]

theorem census_blank (w : Word) (hw : Cat w) (i : ℕ) :
    census (node [] w) i = ((census w i).1 + delta i 0, (census w i).2) := by
  simp only [census,bottoms,← delta_count,mass_node,stat_node _ _ hw]
  have h₁ (f : ℕ → ℕ) : mass f [] = 0 := rfl
  have h₂ (f : ℕ → ℕ) : stat f [] = 0 := rfl
  simp [h₁,h₂,Nat.add_comm]

theorem census_new (w : Word) (hw : w ≠ []) (h : ℕ) :
    census (node w (replicate h 0)) 0 = (h+1, if h = 0 then 0 else 1) ∧
    ∀ i, census (node w (replicate h 0)) (i+1) = census w i := by
  have hf := flat_zero h
  have hc := flat_cat hf
  constructor
  · rw [census,← delta_count,mass_node,delta_zero,zero_mass,delta_count,
      bottoms,stat_node _ _ hc,delta_zero,zero_stat,stat_flat _ hf]
    simp [delta,hw,Nat.add_comm]
  · intro i
    rw [census,census,← delta_count,mass_node,delta_step,delta_count,delta_count,
      bottoms,bottoms,stat_node _ _ hc,delta_step,stat_flat _ hf]
    simp [delta]
    exact count_eq_zero.mpr (by simp)

theorem observe_fuel (z : Marks) (n : ℕ) (hn : (readWord z).length ≤ n) (i : ℕ) :
    census (pairFuel false true n (readWord z)) i = observe (close (makePeaks z)) i := by
  induction n generalizing z i with
  | zero =>
    have hh := length_pos_iff.mpr (read_valid z).2.2
    omega
  | succ n ih =>
    cases z with
    | nil =>
      change census (pairFuel false true (n+1) (node [] [])) i = _
      rw [pairFuel_node _ _ _ _ _ cat_nil]
      simp only [pairStep, Bool.false_eq_true, ite_false, ite_true, pairFuel_nil]
      cases i <;> simp [census,observe,runData_close,makePeaks,node,liftWord,bottoms,stat,drops]
    | cons e z =>
      have hz := read_valid z
      have ht := wrap_longer hz e
      rw [readWord] at hn ⊢
      have hzlen : (readWord z).length ≤ n := by omega
      have hf := pairFuel_spec false true n hz.1 hz.2.1 hzlen
      have hfne := mt (sameLength_empty hf.2.2.1).mp hz.2.2
      rw [makePeaks]
      rcases e with _ | (_ | h)
      · rw [wrap,pairFuel_node _ _ _ _ _ hz.1]
        change census (node [] (pairFuel false true n (readWord z))) i = _
        rw [census_blank _ hf.1,observe_blank,ih z hzlen]
      · rw [wrap,pairFuel_node _ _ _ _ _ cat_nil]
        simp only [pairStep,Bool.false_eq_true,ite_false,hz.2.2,ite_true]
        have hh := census_new _ hfne 0
        have he := observe_new (makePeaks z) 0
        cases i with
        | zero => exact hh.1.trans he.1.symm
        | succ i => exact (hh.2 i).trans ((ih z hzlen i).trans (he.2 i).symm)
      · rw [wrap,pairFuel_node _ _ _ _ _ hz.1]
        have hne : replicate (h+1) 0 ≠ ([] : Word) := by simp
        simp only [pairStep,Bool.false_eq_true,ite_false,hne,hz.2.2,ite_true]
        have hh := census_new _ hfne (h+1)
        have he := observe_new (makePeaks z) (h+1)
        cases i with
        | zero => exact hh.1.trans he.1.symm
        | succ i => exact (hh.2 i).trans ((ih z hzlen i).trans (he.2 i).symm)

theorem path_census {v : Word} (hv : ValidWord v) (i : ℕ) :
    census (map120101 v) i = observe (pathOf v) i := by
  have h := observe_fuel (getMarks v) v.length (by rw [read_get v hv]) i
  rw [read_get v hv] at h
  exact h

theorem path_census_101 {w : Word} (hc : Cat w) (ha : Avoid .p101 w) (hn : w ≠ [])
    (i : ℕ) : census w i = observe (pathOf (map101120 w)) i := by
  have h := map101120_spec hc ha
  have hv : ValidWord (map101120 w) := ⟨h.1,h.2.1,mt (sameLength_empty h.2.2.1).mp hn⟩
  have hs := path_census hv i
  rw [map120101_map101120 hc ha] at hs
  exact hs

theorem observe_pos {p : Mountains} (hp : Valid p) (i : ℕ) :
    0 < (observe p i).1 ↔ i < p.length := by
  by_cases hi : i < p.length
  · have h := (hp.2.1 _ (getElem_mem hi)).1
    simpa [observe,runData,getElem?_eq_getElem hi,hi] using h
  · simp [observe,runData,hi]

theorem levels_101 {w : Word} (hc : Cat w) (ha : Avoid .p101 w) (hn : w ≠ [])
    (i : ℕ) : 0 < w.count i ↔ i ≤ lastLetter (map101120 w) + desc w := by
  have h := map101120_spec hc ha
  have hv : ValidWord (map101120 w) := ⟨h.1,h.2.1,mt (sameLength_empty h.2.2.1).mp hn⟩
  change 0 < (census w i).1 ↔ _
  rw [path_census_101 hc ha hn,observe_pos (valid_pathOf _),(path_stats hv).2.2,h.2.2.2]
  omega

end CatalanPeaks
