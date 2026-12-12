import StreamStates
import CubicLayer

/-! Tagging a vertex by its layer implements time-dependent transitions.
The bound is on the width, without a factor for the number of layers. -/
noncomputable section
namespace BinomialRows.Stream
open Finset Cubic
open scoped Classical

variable {α σ : Type*} (edge : ℕ → σ → α → σ → Prop) (start finish : Set σ)

private def tagged : NFA α (ℕ × σ) where
  start := {s | s.1 = 0 ∧ s.2 ∈ start}
  accept := {s | s.2 ∈ finish}
  step s x := {t | t.1 = s.1+1 ∧ edge s.1 s.2 x t.2}

private theorem tagged_walk (v : List α) (k l : ℕ) (a b : σ) :
    (l,b) ∈ (tagged edge start finish).evalFrom {(k,a)} v ↔
      l = k + v.length ∧ Walk edge k a v b := by
  induction v generalizing k a with
  | nil => simp [Walk,eq_comm]
  | cons x v ih =>
    rw [NFA.evalFrom_cons,NFA.stepSet_singleton,NFA.mem_evalFrom_iff_exists,
      Walk,List.length_cons,show k + (v.length+1) = k+1+v.length by omega]
    constructor
    · rintro ⟨⟨m,u⟩,ht,h⟩
      change m = k+1 ∧ edge k a x u at ht
      obtain ⟨rfl,he⟩ := ht
      obtain ⟨hl,hw⟩ := (ih _ _).mp h
      exact ⟨hl,u,he,hw⟩
    · rintro ⟨hl,u,he,hw⟩
      exact ⟨(k+1,u),⟨rfl,he⟩,(ih _ _).mpr ⟨hl,hw⟩⟩

private theorem tagged_eval (v : List α) (l : ℕ) (b : σ) :
    (l,b) ∈ (tagged edge start finish).eval v ↔
      l = v.length ∧ ∃ a ∈ start, Walk edge 0 a v b := by
  rw [NFA.eval,NFA.mem_evalFrom_iff_exists]
  constructor
  · rintro ⟨⟨k,a⟩,ht,h⟩
    change k = 0 ∧ a ∈ start at ht
    obtain ⟨rfl,ha⟩ := ht
    obtain ⟨hl,hw⟩ := (tagged_walk _ _ _ _ _ _ _ _).mp h
    exact ⟨by simpa using hl,a,ha,hw⟩
  · rintro ⟨rfl,a,ha,hw⟩
    exact ⟨(0,a),⟨rfl,ha⟩,(tagged_walk _ _ _ _ _ _ _ _).mpr ⟨by simp,hw⟩⟩

private theorem tagged_iff (v : List α) :
    v ∈ (tagged edge start finish).accepts ↔ LayerAccepts edge start finish v := by
  constructor
  · rintro ⟨⟨l,b⟩,hb,h⟩
    obtain ⟨_,a,ha,hw⟩ := (tagged_eval _ _ _ _ _ _).mp h
    exact ⟨a,ha,b,hb,hw⟩
  · rintro ⟨a,ha,b,hb,hw⟩
    exact ⟨(v.length,b),hb,(tagged_eval _ _ _ _ _ _).mpr ⟨rfl,a,ha,hw⟩⟩

theorem layers [LinearOrder α] [Fintype α] {n d γ S : ℕ} {L : List α → Prop}
    (hq : 2 ≤ Fintype.card α) (hd : 1 ≤ d)
    (hn : threshold (Fintype.card α) d ≤ n) (hL : Thin (d+2) n γ L)
    (hm : ∀ v : List α, v.length = n → (LayerAccepts edge start finish v ↔ L v))
    (V : ℕ → Finset σ) (hV : ∀ b, b ≤ n → (V b).card ≤ S)
    (hr : ∀ a ∈ start, ∀ v : List α, v.length ≤ n → ∀ b, Walk edge 0 a v b → b ∈ V v.length) :
    Lower (Fintype.card α) d γ n S := by
  refine reachable hq hd hn hL (tagged edge start finish)
    (fun v hv => (tagged_iff _ _ _ _).trans (hm v hv))
    (fun i => (V i).image (Prod.mk i)) (fun i hi => card_image_le.trans (hV i hi)) ?_
  rintro v hv ⟨l,b⟩ h
  obtain ⟨rfl,a,ha,hw⟩ := (tagged_eval _ _ _ _ _ _).mp h
  exact mem_image.mpr ⟨b,hr a ha v hv b hw,rfl⟩

end BinomialRows.Stream

#print axioms BinomialRows.Stream.layers
