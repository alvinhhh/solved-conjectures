import WalkLabels
import Mathlib.Logic.Encodable.Basic

/-! Embed a labeled witness into the common universe for extremal values. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β] {G : Graph α}
  {φ : α → β} {M : ℝ} {n m : ℕ}

omit [DecidableEq α] in
theorem relabel_exists (F : Graph α) (hi : Function.Injective φ) :
    ∃ H : Graph β, Relabel F H φ := by
  let Q := fun a : β => (F.V.filter (fun v => φ v = a)).biUnion (fun v => (F.N v).image φ)
  have eq (a b : β) : b ∈ Q a ↔ ∃ v, φ v = a ∧ ∃ w ∈ F.N v, φ w = b := by
    constructor
    · intro h
      obtain ⟨v,hv,hb⟩ := mem_biUnion.mp h
      exact ⟨v,(mem_filter.mp hv).2,mem_image.mp hb⟩
    · rintro ⟨v,hv,w,hw,rfl⟩
      exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨F.mem_of_adj hw,hv⟩,mem_image_of_mem _ hw⟩
  have hq (u : α) : Q (φ u) = (F.N u).image φ := by
    ext b
    rw [eq, mem_image]
    constructor
    · rintro ⟨v,hv,hb⟩
      exact hi hv ▸ hb
    · exact fun h => ⟨u,rfl,h⟩
  refine ⟨⟨F.V.image φ,Q,?_,?_,?_⟩,⟨hi,rfl,fun u _ => hq u⟩⟩
  · intro a b hb
    obtain ⟨v,_,w,hw,rfl⟩ := (eq a b).mp hb
    exact mem_image_of_mem _ (F.sub v hw)
  · intro a b hb
    obtain ⟨v,rfl,w,hw,rfl⟩ := (eq a b).mp hb
    exact (eq _ _).mpr ⟨w,rfl,v,F.flip hw,rfl⟩
  · intro a h
    obtain ⟨v,rfl,w,hw,he⟩ := (eq a a).mp h
    exact F.adj_ne hw (hi he).symm

theorem Peak.mem_values [Encodable α] (hp : G.Peak M) (hc : G.Connected)
    (hn : G.V.card = n) (hm : G.mass G.V = 2*m) : M ∈ Values n m := by
  obtain ⟨H,e⟩ := relabel_exists G Encodable.encode_injective
  exact ⟨H,e.connected hc,e.order.trans hn,e.volume.trans hm,e.peak hc hp⟩

end WalkExtrema.Graph
