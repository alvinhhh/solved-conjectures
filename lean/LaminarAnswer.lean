import LaminarGround
import LaminarStart
import LaminarLeft
import LaminarRight
import LaminarMass
import LaminarPayment
import LaminarOmit
import LaminarRotations
import LaminarAuxSet

/-!
# No consistent extension of laminar proportionality

The rule may distinguish voters with identical ballots. We need nonemptiness
and proportionality only on laminar profiles for a fixed committee size of 65.
-/

noncomputable section
namespace LaminarConsistency
open Finset
open scoped Classical

theorem initialValid (s : Bool) (i : Fin 5) :
    Laminar approval (mass (start s i)) 65 ∧ pop (mass (start s i)) = 2127125 := by
  rw [start_rows]
  have hcard : ({designated i}ᶜ : Finset (Fin 19)).card = 18 := by
    rw [card_compl, Fintype.card_fin, card_singleton]
  have first := starter s {designated i} 1 294525 294525 (by decide) (by decide)
    (by simp) (by decide) (by decide) (by decide)
  have second := starter (!s) {designated i}ᶜ 2 117810 58905 (by decide) (by decide)
    (by omega) (by decide) (by decide) (by decide)
  rw [card_singleton] at first
  rw [hcard] at second
  exact joinStart s (designated i) first second

theorem initialWinner {s : Bool} {i : Fin 5} {W : Finset Candidate}
    (h : LP approval (mass (start s i)) 65 W) : ∃ a, W = omitPair s a := by
  have hp : 0 < mass (start s i) (.core s) := by
    cases s <;>
      change 0 < (({i} : Finset (Fin 5)) ×ˢ range 294525).card <;> simp
  have pay := h.payment (.core s) hp (cost s) 589050 (core_price s i)
  rw [(initialValid s i).2] at pay
  exact force_start s W h.properties.2.2 (by omega)

theorem rotationValid {i j : Fin 5} (m : Schedule i j) (s a b : Bool) (r : Fin 935)
    (sizes :
      (univ.filter fun f => r ∈ m.low f).card = 4 ∧
      (univ.filter fun d => r ∈ m.u d).card = 12 ∧
      (univ.filter fun d => r ∈ m.v d).card = 2 ∧
      Disjoint (univ.filter fun d => r ∈ m.u d) (univ.filter fun d => r ∈ m.v d)) :
    Laminar approval (row m s a b r) 65 := by
  rcases sizes with ⟨hl, hk, hj, hd⟩
  rw [aux_rows]
  apply joinAux s _ _ hd hk hj
  · apply leftTree _ _ _ _ _ hk
    rw [card_compl, Fintype.card_fin, hl]
  · exact rightTree _ _ _ _ hl hj

/-- Even with a fixed population of available labels and a fixed candidate
set, consistency contradicts proportionality on the laminar subelectorates. -/
theorem impossible (R : Rule Ballot (Finset Candidate)) (hc : Consistent R)
    (hne : ∀ t, Laminar approval (mass t) 65 → (R t).Nonempty)
    (hlp : ∀ t, Laminar approval (mass t) 65 → ∀ W ∈ R t, LP approval (mass t) 65 W) :
    False := by
  have hx : ∀ (s : Bool) (i : Fin 5), ∃ a, omitPair s a ∈ R (start s i) := by
    intro s i
    have h := (initialValid s i).1
    obtain ⟨W, hw⟩ := hne _ h
    obtain ⟨a, rfl⟩ := initialWinner (hlp _ h _ hw)
    exact ⟨a, hw⟩
  apply no_consistent_rule R hc (omitPair false) (omitPair true) different_omissions
    (hx false) (hx true)
  intro i j hij a b
  obtain ⟨m, hm⟩ := schedule_exists i j hij
  have exactRow : ∀ (s : Bool) (r : Fin 935),
      Forces R (omitPair s (if s then b else a)) (row m s a b r) := by
    intro s r t ht
    have hv : Laminar approval (mass t) 65 := ht.symm ▸ rotationValid m s a b r (hm r)
    have only : ∀ W ∈ R t, W = omitPair s (if s then b else a) := by
      intro W hw
      have prop := (hlp _ hv _ hw).properties
      rw [ht] at prop
      exact force_row m s a b r W prop.2.2 prop.2.1
    ext W
    constructor
    · exact fun hw => Set.mem_singleton_iff.mpr (only W hw)
    · intro hw
      obtain ⟨Z,hz⟩ := hne _ hv
      exact (show Z = W from (only Z hz).trans (Set.mem_singleton_iff.mp hw).symm) ▸ hz
  exact ⟨m,exactRow false,exactRow true⟩

end LaminarConsistency
end
