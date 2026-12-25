import TwinPairs
import TwinStars
import TwinGeometry
import TwinTorsion
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Abel

namespace TwinTrade

abbrev Cube (k : ℕ) := Fin k → ZMod 2

variable {I P G H : Type}

/-- Every column meets the same distinguished row. -/
theorem connected (p : Pattern I P) : Connected p := by
  have cover (a : Label I) : ∃ x, row x = (.inl false : Row I P) ∧ col p x = a := by
    rcases a with ⟨_|_,i⟩
    · exact ⟨.inr (.inl i),rfl,rfl⟩
    · exact ⟨.inl i,rfl,rfl⟩
  intro Q hr hc x y
  obtain ⟨a,ra,ca⟩ := cover (col p x)
  obtain ⟨b,rb,cb⟩ := cover (col p y)
  obtain ⟨r,c,_⟩ := stars p
  exact (c Q hc x a ca.symm).trans ((r Q hr a b (ra.trans rb.symm)).trans (c Q hc b y cb))

theorem transfer [AddCommGroup G] [AddCommGroup H] {p : Pattern I P}
    (h : Embeds p G) (f : G →+ H) (hf : Function.Injective f) : Embeds p H := by
  obtain ⟨r,c,s,hr,hc,hs,e⟩ := h
  refine ⟨f ∘ r,f ∘ c,f ∘ s,hf.comp hr,hf.comp hc,hf.comp hs,fun x => ?_⟩
  simpa only [Function.comp_apply,map_add,map_zero] using congrArg f (e x)

/-- The four unmodified white cells impose one nonzero involution per index. -/
theorem necessary [Fintype I] [AddCommGroup G] {n : ℕ}
    (hI : Fintype.card I = 2 ^ n) (p : Pattern I P) (h : Embeds p G) :
    ∃ f : Cube (n+1) →+ G, Function.Injective f := by
  obtain ⟨r,c,s,hr,_,_,e⟩ := h
  apply force_cube hI (fun i => r (.inr (.inl i)) - r (.inl false))
  · intro i j hij
    exact Sum.inl.inj (Sum.inr.inj (hr (sub_left_inj.mp hij)))
  · intro i hzero
    cases hr (sub_eq_zero.mp hzero)
  · intro i
    have a : r (.inl false) + c (true,i) + s (false,i) = 0 := e (.inl i)
    have b : r (.inl false) + c (false,i) + s (true,i) = 0 := e (.inr (.inl i))
    have d : r (.inr (.inl i)) + c (false,i) + s (false,i) = 0 :=
      e (.inr (.inr (.inl i)))
    have f : r (.inr (.inl i)) + c (true,i) + s (true,i) = 0 :=
      e (.inr (.inr (.inr (.inl i))))
    calc
      _ = ((r (.inr (.inl i)) + c (false,i) + s (false,i)) +
           (r (.inr (.inl i)) + c (true,i) + s (true,i))) -
          ((r (.inl false) + c (true,i) + s (false,i)) +
           (r (.inl false) + c (false,i) + s (true,i))) := by abel
      _ = 0 := by rw [a,b,d,f,sub_self]

theorem cube_card (k : ℕ) : Fintype.card (Cube k) = 2 ^ k := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]

theorem cube_model {F : Type} [Field F] [Fintype F] [CharP F 2]
    {n : ℕ} (hc : Fintype.card F = 2 ^ n) : Nonempty ((F × ZMod 2) ≃+ Cube (n+1)) := by
  obtain ⟨f,hf⟩ := force_cube hc (fun x : F => (x,(1 : ZMod 2)))
    (fun _ _ h => congrArg Prod.fst h)
    (fun _ h => one_ne_zero (congrArg Prod.snd h))
    (fun x => Prod.ext (CharTwo.add_self_eq_zero x) (CharTwo.add_self_eq_zero (1 : ZMod 2)))
  have hb : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,?_⟩
    rw [cube_card,Fintype.card_prod,hc,ZMod.card,pow_succ]
  exact ⟨(AddEquiv.ofBijective f hb).symm⟩

theorem generator_exists {F : Type} [Field F] [Fintype F] (hc : 4 ≤ Fintype.card F) :
    ∃ u : F, Generator u := by
  obtain ⟨v,hv⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  refine ⟨v,v.ne_zero,?_,?_⟩
  · intro e
    have he : v ^ 2 = 1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using e)
    have hh := Nat.le_of_dvd (by decide : 0 < 2) (orderOf_dvd_iff_pow_eq_one.mpr he)
    rw [orderOf_eq_card_of_forall_mem_powers hv, Nat.card_units, Nat.card_eq_fintype_card] at hh
    omega
  · intro x hx
    obtain ⟨m,hm⟩ := hv (Units.mk0 x hx)
    exact ⟨m,by simpa only [Units.val_pow_eq_pow_val,Units.val_mk0] using congrArg Units.val hm⟩

end TwinTrade

#print axioms TwinTrade.Cube
#print axioms TwinTrade.connected
#print axioms TwinTrade.transfer
#print axioms TwinTrade.necessary
#print axioms TwinTrade.cube_card
#print axioms TwinTrade.cube_model
#print axioms TwinTrade.generator_exists
