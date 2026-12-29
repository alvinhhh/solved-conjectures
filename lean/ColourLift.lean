import ColourTransfer
import ColourPermute
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
A list of supports forgets the names of the copies inside each clique.
Each transfer has a lift from the current labelled colouring. At the end
the unused colour lets us restore the intended names.
-/
namespace ColourPatch

open Finset

variable {V U C : Type} [DecidableEq V] [Fintype U] [DecidableEq C] [Fintype C]
variable {G : SimpleGraph V} {p : U → V} {f g : U → C}

theorem count_uses (hf : Proper G p f) (v : V) :
    count univ (uses p f) v = (univ.filter fun x => p x = v).card := by
  let t := univ.filter fun x => p x = v
  have hi : Set.InjOn f (t : Set U) := by
    intro x hx y hy he
    exact (hf x y he).1 ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have ht : (univ.filter fun i => v ∈ uses p f i) = t.image f := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_uses, mem_image, t]
    exact exists_congr fun _ => and_comm
  unfold count
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ht, card_image_iff.mpr hi]

theorem transfer_copy (hf : Proper G p f) {Y : C → Finset V}
    (h : Step (Independent G) univ (uses p f) Y) :
    ∃ g, Move G p f g ∧ uses p g = Y := by
  obtain ⟨i, _, j, _, v, hv, hij, hn, _, ha, he, hi, ho⟩ := h
  obtain ⟨x, rfl, rfl⟩ := mem_uses.mp hv
  have safe (z : U) (_ : z ≠ x) (hz : f z = j) :
      p x ≠ p z ∧ ¬ G.Adj (p x) (p z) := by
    have hz' : p z ∈ uses p f j := mem_uses.mpr ⟨z, hz, rfl⟩
    exact ⟨fun e => hn (e.symm ▸ hz'),
      ha _ (mem_insert_self _ _) _ (mem_insert_of_mem hz')⟩
  obtain ⟨g, hm, rfl, hr⟩ := permuteMove hf x j hij safe
  obtain ⟨he', hi', ho'⟩ := support_change (g := g) hf hij (fun y hy => (hr y hy).symm)
  refine ⟨g, hm, ?_⟩
  funext l
  by_cases a : l = f x
  · exact a.symm ▸ he'.trans he.symm
  by_cases b : l = g x
  · exact b.symm ▸ hi'.trans hi.symm
  exact (ho' l a b).trans (ho l a b).symm

theorem transfer_walk (hf : Proper G p f) {Y : C → Finset V}
    (h : Route (Independent G) univ (uses p f) Y) :
    ∃ g, Walk G p f g ∧ Proper G p g ∧ uses p g = Y := by
  induction h with
  | refl => exact ⟨f, .refl, hf, rfl⟩
  | tail _ step ih =>
    obtain ⟨u, hu, hp, he⟩ := ih
    rw [← he] at step
    obtain ⟨v, hv, h'⟩ := transfer_copy hp step
    exact ⟨v, .tail hu hv, hv.2.1, h'⟩

omit [DecidableEq V] [Fintype U] [DecidableEq C] [Fintype C] in
theorem walk_reverse (h : Walk G p f g) : Walk G p g f := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨ha, hb, x, hx, hr⟩ := step
    exact .head ⟨hb, ha, x, Ne.symm hx, fun z hz => (hr z hz).symm⟩ ih

theorem connect_copies [Fintype V] {d : ℕ}
    (h : smallBlocks V C d)
    (hl : shortRoutes (Independent G) (d + Fintype.card V + 1) C)
    (hp : Function.Surjective p) (hf : Proper G p f) (hg : Proper G p g)
    (hs : Spare g) : Walk G p f g := by
  have hb : balanced univ (uses p f) (uses p g) :=
    fun v => (count_uses hf v).trans (count_uses hg v).symm
  have hw := global_route h hl (uses_independent hf) (uses_independent hg)
    hb (covers_uses hp f) (spare_uses hs)
  obtain ⟨k, hfk, hk, he⟩ := transfer_walk hf hw
  exact hfk.trans (align hk hg he hs)

end ColourPatch
