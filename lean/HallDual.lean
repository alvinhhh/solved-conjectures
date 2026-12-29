import HallSeparation
import HallConsistency

/-! When the complementary group has a digit chart, its prefix
partitions give a nested family of period constraints on the code. -/

namespace HallShift.Chart

variable {P Q : Type} {n p : ℕ} [AddCommGroup P] [AddCommGroup Q] [Fintype Q]
    (d : Chart Q n p) (f : P → Q) (b : Q → P)

def kernelAt (i : Fin n) : AddSubgroup P :=
  periods (fun x => fun j : {k : Fin n // k ≤ i} => d.read (f x) j.val)

theorem nested : Antitone (d.kernelAt f) := by
  intro i j le u h x y e
  funext k
  exact congrFun (h x y e) ⟨k.val,k.property.trans le⟩

def Compatible : Prop :=
  ∀ i y z, Before d.read i y z → b y - b z ∈ d.kernelAt f i

variable [Fintype P]

omit [Fintype P] in
theorem sufficient (hc : d.Compatible f b) : Code (steps f) (graph b) := by
  apply separation.mpr
  intro x x' y z he eq
  by_contra ne
  obtain ⟨i,s⟩ := d.first ne
  have e := hc i y z s.1 x x' he
  exact (d.same _ _ _ _ _ s eq).2 (congrFun e ⟨i,le_rfl⟩)

theorem compatible [NeZero p] (cop : (Fintype.card P).Coprime (Fintype.card Q))
    (h : Code (steps f) (graph b)) : d.Compatible f b := by
  have g := swap_code h
  obtain ⟨T,sel⟩ := d.choose_table cop.symm (dvd_refl _) g
  have agree := d.coherence cop.symm (dvd_refl _) g sel
  let t : d.Address (steps b) := fun _ => 0
  have read (x : P) : T x t = f x := (sel x t).1
  intro i y z pre x w e
  funext j
  change d.read (f x) j.val = d.read (f w) j.val
  by_cases same : f x = f w
  · rw [same]
  obtain ⟨k,split⟩ := d.first same
  rcases lt_or_ge j.val k with lt | le
  · exact split.1 _ lt
  exfalso
  have hk : d.active (steps b) k := ⟨f x,f w,split⟩
  have mem : x - w ∈ d.jumps (steps b) k := by
    rw [e]
    exact d.jump_mem (steps b) (x := y) (y := z)
      (fun r hr => pre r (hr.trans_le (le.trans j.property)))
  apply split.2
  simpa only [read] using agree k hk x w t t mem rfl

theorem dual [NeZero p] (cop : (Fintype.card P).Coprime (Fintype.card Q)) :
    Code (steps f) (graph b) ↔ d.Compatible f b :=
  ⟨d.compatible f b cop,d.sufficient f b⟩

end HallShift.Chart
