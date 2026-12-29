import HallTables

/-! One independent function per active level. Arbitrary functions give
a consistent table, and different functions give different center sets. -/

namespace HallShift.Chart

open scoped Classical

variable {P Q I : Type} {n p : ℕ} [AddCommGroup P] [Fintype P]
    [AddCommGroup Q] (d : Chart P n p) (a : I → P × Q)

abbrev Slot (i : d.Red a) := (Q ⧸ d.jumps a i.val) × d.Prefix a i.val
abbrev Labels := ∀ i : d.Red a, d.Slot a i → Fin p

def index (i : d.Red a) (y : Q) (t : d.Address a) : d.Slot a i :=
  (y,d.cut a i.val t)

theorem reach [NeZero p] (i : d.Red a) (s : d.Slot a i) :
    ∃ y t, d.index a i y t = s := by
  obtain ⟨y,hy⟩ := QuotientAddGroup.mk'_surjective (d.jumps a i.val) s.1
  obtain ⟨t,ht⟩ := d.cut_onto a i.val s.2
  exact ⟨y,t,Prod.ext hy ht⟩

noncomputable def decode (F : d.Labels a) : d.Table a := fun y t =>
  d.read.symm fun i => if h : d.active a i
    then F ⟨i,h⟩ (d.index a ⟨i,h⟩ y t) else t ⟨i,h⟩

theorem lookup (F : d.Labels a) (i : d.Red a) (y : Q) (t : d.Address a) :
    d.read (d.decode a F y t) i.val = F i (d.index a i y t) := by
  simp [decode,i.property]

theorem reads (F : d.Labels a) : d.Reads a (d.decode a F) := by
  intro y t
  funext j
  simp [addr,decode,j.property]

theorem consistent (F : d.Labels a) : d.Coherent a (d.decode a F) := by
  intro i hi y z t u eq ec
  let j : d.Red a := ⟨i,hi⟩
  have h : d.index a j y t = d.index a j z u :=
    Prod.ext (QuotientAddGroup.eq_iff_sub_mem.mpr eq) ec
  exact (d.lookup a F j y t).trans ((congrArg (F j) h).trans (d.lookup a F j z u).symm)

noncomputable def output (F : d.Labels a) : Set (P × Q) := d.centers a (d.decode a F)

theorem distinct [NeZero p] : Function.Injective (d.output a) := by
  intro F G eq
  have same (y : Q) (t : d.Address a) : d.decode a F y t = d.decode a G y t := by
    have mem : (d.decode a F y t,y) ∈ d.output a G := by
      rw [← eq]
      exact d.contains a (d.decode a F) y t
    have hm := d.reads_unique a (d.reads a G) mem
    rw [d.reads a F y t] at hm
    exact hm.symm
  funext i s
  obtain ⟨y,t,rfl⟩ := d.reach a i s
  rw [← d.lookup a F i y t,← d.lookup a G i y t,same]

theorem output_code [Fintype I] [Fintype Q] (bij : Function.Bijective (d.key a))
    (F : d.Labels a) : Code a (d.output a F) :=
  d.realize bij (d.reads a F) (d.consistent a F)

end HallShift.Chart
