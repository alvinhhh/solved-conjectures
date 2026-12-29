import HallTelescoping
import HallNormalize
import HallRadix

/-! Count the complements of a graph over an arbitrary coprime group,
when the opposite factor is cyclic of prime-power order. -/

namespace HallShift.Chart

open scoped Classical
open HallShift.Tree

variable {P Q : Type} [AddCommGroup P] [AddCommGroup Q] [Fintype P] [Fintype Q]
    {p n : ℕ} [NeZero p] (d : Chart Q n p) (f : P → Q)

abbrev Records := P × Increments p (d.kernelAt f)

def build (a : d.Records f) : Q → P :=
  fun y => label (d.kernelAt f) a.1 a.2 (d.read y)

omit [Fintype P] [NeZero p] in
theorem commute (b : Q → P) :
    d.Compatible f b ↔ Respects (d.kernelAt f) (fun w => b (d.read.symm w)) := by
  constructor
  · intro h i x y e
    apply h
    simpa only [Before,id_eq,Equiv.apply_symm_apply] using e
  · intro h i x y e
    simpa only [Equiv.symm_apply_apply] using h i (d.read x) (d.read y) e

omit [Fintype P] in
theorem constructed (a : d.Records f) : Code (steps f) (graph (d.build f a)) := by
  apply d.sufficient
  apply (d.commute f _).mpr
  simp only [build,Equiv.apply_symm_apply]
  exact valid _ (d.nested f) a.1 a.2

theorem build_bijective (cop : (Fintype.card P).Coprime (Fintype.card Q)) :
    Function.Bijective (fun a : d.Records f =>
      (⟨graph (d.build f a),d.constructed f a⟩ : All (steps f))) := by
  constructor
  · intro a c e
    have eq : graph (d.build f a) = graph (d.build f c) := congrArg Subtype.val e
    apply label_inj
    funext w
    let y := d.read.symm w
    have hc : (d.build f a y,y) ∈ graph (d.build f c) := by rw [← eq]; rfl
    change d.build f a y = d.build f c y at hc
    simpa only [build,y,Equiv.apply_symm_apply] using hc
  · rintro ⟨B,h⟩
    obtain ⟨b,rfl,_⟩ := code_graph cop h
    have hc := (d.commute f b).mp ((d.dual f b cop).mp h)
    let g := fun w => b (d.read.symm w)
    let a : d.Records f := (g 0,extract _ g hc)
    refine ⟨a,Subtype.ext ?_⟩
    change graph (d.build f a) = graph b
    apply congrArg graph
    funext y
    change label _ (g 0) (extract _ g hc) (d.read y) = b y
    rw [restore]
    simp only [g,Equiv.symm_apply_apply]

noncomputable def dualProduct : ℕ :=
  ∏ i : Fin n, Fintype.card (d.kernelAt f i) ^ (p^i.val * (p-1))

theorem tree_count (cop : (Fintype.card P).Coprime (Fintype.card Q)) :
    Fintype.card (All (steps f)) = Fintype.card P * d.dualProduct f ∧
    Fintype.card (Fixed (steps f)) = d.dualProduct f := by
  have h : Fintype.card (All (steps f)) = Fintype.card P * d.dualProduct f := by
    rw [← Fintype.card_congr (Equiv.ofBijective _ (d.build_bijective f cop))]
    unfold Records Increments dualProduct
    rw [Fintype.card_prod,Fintype.card_pi]
    simp only [Fintype.card_fun,edge_size]
  exact ⟨h,Nat.eq_of_mul_eq_mul_left Fintype.card_pos ((normalize (steps f)).trans h)⟩

end HallShift.Chart
