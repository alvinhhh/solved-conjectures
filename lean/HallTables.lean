import HallConsistency

/-! Fill the complement from any consistent table by excluding a first
differing digit and then counting the resulting disjoint translates. -/

namespace HallShift.Chart

open scoped Classical

variable {P Q I : Type} {n p : ℕ} [AddCommGroup P] [Fintype P]
    (d : Chart P n p) (a : I → P × Q)

def Reads (T : d.Table a) : Prop := ∀ y t, d.addr a (T y t) = t

def centers (T : d.Table a) : Set (P × Q) :=
  Set.range fun b : d.Address a × Q => (T b.2 b.1,b.2)

theorem contains (T : d.Table a) (y : Q) (u : d.Address a) :
    (T y u,y) ∈ d.centers a T := ⟨(u,y),rfl⟩

theorem reads_unique {T : d.Table a} (h : d.Reads a T)
    {x : P} {y : Q} (hx : (x,y) ∈ d.centers a T) :
    T y (d.addr a x) = x := by
  obtain ⟨⟨t,z⟩,he⟩ := hx
  change (T z t,z) = (x,y) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  rw [h]

theorem center_size [Fintype Q] {T : d.Table a} (h : d.Reads a T) :
    Fintype.card (d.centers a T) = Fintype.card (d.Address a) * Fintype.card Q := by
  rw [← Fintype.card_prod]
  symm
  refine Fintype.card_congr (Equiv.ofInjective
    (fun b : d.Address a × Q => (T b.2 b.1,b.2)) ?_)
  rintro ⟨t,y⟩ ⟨u,z⟩ he
  change (T y t,y) = (T z u,z) at he
  obtain ⟨hc,rfl⟩ := Prod.mk.inj he
  have ht := congrArg (d.addr a) hc
  rw [h,h] at ht
  rw [ht]

variable [AddCommGroup Q] [Fintype Q] [Fintype I] {a : I → P × Q}

theorem realize (bij : Function.Bijective (d.key a)) {T : d.Table a}
    (h : d.Reads a T) (c : d.Coherent a T) : Code a (d.centers a T) := by
  apply fill
  · rw [d.center_size a h,← mul_assoc,
        Fintype.card_congr (Equiv.ofBijective _ bij),d.capacity a,Fintype.card_prod]
  rintro r s _ ⟨⟨t,y⟩,rfl⟩ _ ⟨⟨u,z⟩,rfl⟩ he
  change a r - a s = (T y t,y) - (T z u,z) at he
  have ep : (a r).1 - (a s).1 = T y t - T z u := congrArg Prod.fst he
  have eq : (a r).2 - (a s).2 = y - z := congrArg Prod.snd he
  suffices (a r).1 = (a s).1 by
    apply bij.injective
    exact funext fun i => congrArg (fun t => d.read t i.val) this
  by_contra ne
  obtain ⟨i,hs⟩ := d.first ne
  have hh := d.same _ _ _ _ _ hs ep
  apply hh.2
  apply c i ⟨r,s,hs⟩ y z t u
  · rw [← eq]
    exact d.jump_mem a hs.1
  · rw [← h y t,← h z u]
    funext j
    exact hh.1 j.val.val j.property

theorem recover (cop : (Fintype.card P).Coprime (Fintype.card Q))
    (size : Fintype.card I ∣ Fintype.card P) {B : Set (P × Q)}
    (h : Code a B) {T : d.Table a} (sel : d.Selects a T B) :
    d.centers a T = B := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨⟨t,z⟩,he⟩
    exact he ▸ (sel z t).1
  · intro hx
    let u := d.addr a x
    have eq : (⟨T y u,(sel y u).1⟩ : fiber B y) = ⟨x,hx⟩ :=
      d.address_injective cop size h y (sel y u).2
    have e : T y u = x := congrArg Subtype.val eq
    exact ⟨(u,y),Prod.ext e rfl⟩

end HallShift.Chart
