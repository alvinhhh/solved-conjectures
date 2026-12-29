import HallChart

/-! Distinct steps use disjoint first differences from those available
within each fiber. Both restrictions attain their full capacities. -/

namespace HallShift.Chart

open scoped Classical

variable {P Q I : Type} {n p : ℕ} [AddCommGroup P] [Fintype P]
    [AddCommGroup Q] [Fintype Q] [Fintype I]
    (d : Chart P n p) {a : I → P × Q} {B : Set (P × Q)}
    (cop : (Fintype.card P).Coprime (Fintype.card Q))
    (size : Fintype.card I ∣ Fintype.card P)

def address (a : I → P × Q) (B : Set (P × Q)) (y : Q) (x : fiber B y) :
    d.Address a := d.addr a x.val

include cop size

theorem clash (h : Code a B) {i : Fin n} {r s : I} {u v : P} {y z : Q}
    (ha : Split d.read i (a r).1 (a s).1)
    (hb : Split d.read i u v)
    (hu : (u,y) ∈ B) (hv : (v,z) ∈ B)
    {l : ℕ} (eq : l • ((a r).2 - (a s).2) = y - z) : False := by
  obtain ⟨k,hk,he⟩ := d.align _ _ _ _ _ ha hb
  have e := h.cross cop size hk hu hv he eq
  exact ha.2 (by rw [e])

theorem address_injective (h : Code a B) (y : Q) :
    Function.Injective (d.address a B y) := by
  intro x x' he
  apply Subtype.ext
  by_contra ne
  obtain ⟨i,hs⟩ := d.first ne
  by_cases hi : d.active a i
  · obtain ⟨r,s,hh⟩ := hi
    exact d.clash cop size h hh hs x.property x'.property
      (l := 0) (by rw [zero_smul,sub_self])
  · exact hs.2 (congrFun he ⟨i,hi⟩)

theorem saturated [NeZero p] (h : Code a B) (y : Q) :
    Function.Bijective (d.key a) ∧ Function.Bijective (d.address a B y) := by
  have h1 := d.key_injective a (h.erase cop size)
  have h2 := d.address_injective cop size h y
  have hs := (h.fiber_code (cop.symm.of_dvd_right size) y).size
  have hprod : Function.Bijective (Prod.map (d.key a) (d.address a B y)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨h1.prodMap h2,?_⟩
    rw [Fintype.card_prod,Fintype.card_prod,hs,d.capacity a]
  have hboth := Prod.map_surjective.mp hprod.surjective
  exact ⟨⟨h1,hboth.1⟩,h2,hboth.2⟩

theorem necessity [NeZero p] (h : Code a B) :
    Function.Bijective (d.key a) := (d.saturated cop size h 0).1

end HallShift.Chart
