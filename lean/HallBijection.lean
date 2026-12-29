import HallParameters

/-! Reconstruction from every code and the resulting parameter bijection. -/

namespace HallShift.Chart

open scoped Classical

variable {P Q I : Type} {n p : ℕ} [AddCommGroup P] [Fintype P]
    [AddCommGroup Q] [NeZero p] (d : Chart P n p) (a : I → P × Q)

theorem represent {T : d.Table a} (h : d.Reads a T) (g : d.Coherent a T) :
    ∃ F : d.Labels a, d.decode a F = T := by
  have single (i : d.Red a) (s : d.Slot a i) :
      ∃ b : Fin p, ∀ y t, d.index a i y t = s → d.read (T y t) i.val = b := by
    obtain ⟨z,u,rfl⟩ := d.reach a i s
    refine ⟨d.read (T z u) i.val,?_⟩
    intro y t he
    exact g i.val i.property y z t u (QuotientAddGroup.eq_iff_sub_mem.mp
      (congrArg Prod.fst he)) (congrArg Prod.snd he)
  let F : d.Labels a := fun i s => (single i s).choose
  refine ⟨F,?_⟩
  funext y t
  apply d.read.injective
  funext i
  by_cases hi : d.active a i
  · let j : d.Red a := ⟨i,hi⟩
    exact (d.lookup a F j y t).trans ((single j _).choose_spec y t rfl).symm
  · let j : d.Blue a := ⟨i,hi⟩
    exact (congrFun (d.reads a F y t) j).trans (congrFun (h y t) j).symm

variable [Fintype Q] [Fintype I]
    (cop : (Fintype.card P).Coprime (Fintype.card Q))
    (size : Fintype.card I ∣ Fintype.card P)

include cop size

theorem characterization : (∃ B, Code a B) ↔ Function.Bijective (d.key a) := by
  constructor
  · rintro ⟨B,h⟩
    exact d.necessity cop size h
  · intro bij
    exact ⟨_,d.output_code a bij (fun _ _ => 0)⟩

theorem all_outputs {B : Set (P × Q)} (h : Code a B) :
    ∃! F, d.output a F = B := by
  obtain ⟨T,sel⟩ := d.choose_table cop size h
  obtain ⟨F,hF⟩ := d.represent a (fun y t => (sel y t).2) (d.coherence cop size h sel)
  have e : d.output a F = B := by
    unfold output
    rw [hF]
    exact d.recover cop size h sel
  exact ⟨F,e,fun _ hg => d.distinct a (hg.trans e.symm)⟩

theorem labels_bijective (bij : Function.Bijective (d.key a)) :
    Function.Bijective (fun F : d.Labels a =>
      (⟨d.output a F,d.output_code a bij F⟩ : {B // Code a B})) := by
  constructor
  · intro F G he
    exact d.distinct a (congrArg Subtype.val he)
  · rintro ⟨B,h⟩
    obtain ⟨F,hF,_⟩ := d.all_outputs a cop size h
    exact ⟨F,Subtype.ext hF⟩

end HallShift.Chart
