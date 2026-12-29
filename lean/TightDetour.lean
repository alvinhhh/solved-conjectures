import TightSolution

/-! Connectivity of the host suffices for passage between visible vertices
when the visible degree is more than half the host degree. -/

namespace TightCayley.Pattern.Layout

variable {V D H : Type} {P : Pattern V D} [AddCommGroup H] (E : P.Layout H)

/-- Every property stable under visible edges and passage across a single
omitted vertex propagates to the whole visible part. -/
theorem lift_passage {b : V} (hs : Spans (fun s w => w + E.dir s) (E.pos b))
    (hw : E.Boundary) (C : V → Prop) (init : C b)
    (edge : ∀ {x s y}, C x → P.arc x s y → C y)
    (passage : ∀ {w : H}, (¬∃ v, E.pos v = w) →
      ∀ {x y : V} {s t : D}, E.pos x = w + E.dir s → E.pos y = w + E.dir t →
        C x → C y) : ∀ v, C v := by
  let R (w : H) : Prop := (∃ v, E.pos v = w ∧ C v) ∨
    ((¬∃ v, E.pos v = w) ∧ ∀ (t : D) (v : V), E.pos v = w + E.dir t → C v)
  have all : ∀ w, R w := by
    refine hs R (.inl ⟨b,rfl,init⟩) ?_
    intro s w h
    rcases h with ⟨x,rfl,hx⟩ | ⟨hole,neigh⟩
    · by_cases h : ∃ y, E.pos y = E.pos x + E.dir s
      · obtain ⟨y,hy⟩ := h
        exact .inl ⟨y,hy,edge hx ((E.exact_arc x s y).mpr hy)⟩
      · refine .inr ⟨h,fun t y hy => passage h (s := P.rev s) ?_ hy hx⟩
        rw [E.neg,add_neg_cancel_right]
    · obtain ⟨v,hv⟩ := hw w hole s
      exact .inl ⟨v,hv,neigh s v hv⟩
  intro v
  rcases all (E.pos v) with ⟨x,e,hx⟩ | ⟨h,_⟩
  · exact E.pos_inj e ▸ hx
  · exact (h ⟨v,rfl⟩).elim

/-- A shared visible direction replaces two steps through a hole by four
visible steps in the same host. -/
theorem detour (hw : E.Boundary) {w : H} (hole : ¬∃ v, E.pos v = w)
    {x y : V} {s t u : D} (hx : E.pos x = w + E.dir s)
    (hy : E.pos y = w + E.dir t) (ax : P.Used x u) (ay : P.Used y u) :
    ∃ a b c, P.arc x u a ∧ P.arc a (P.rev s) b ∧ P.arc b t c ∧ P.arc c (P.rev u) y := by
  obtain ⟨a,ha⟩ := ax
  obtain ⟨c,hc⟩ := ay
  obtain ⟨b,hb⟩ := hw w hole u
  refine ⟨a,b,c,ha,(E.exact_arc _ _ _).mpr ?_,(E.exact_arc _ _ _).mpr ?_,P.reverse hc⟩
  · rw [hb,(E.exact_arc x u a).mp ha,hx,E.neg,add_right_comm w (E.dir s),
      add_neg_cancel_right]
  · rw [hb,(E.exact_arc y u c).mp hc,hy,add_right_comm]

theorem strict_connected [Fintype D] {k : ℕ} (hr : P.Regular k)
    (hd : Fintype.card D < 2*k) (hw : E.Boundary)
    (hs : ∀ b : V, Spans (fun s w => w + E.dir s) (E.pos b)) : P.Connected := by
  intro b C init edge
  refine E.lift_passage (hs b) hw C init edge ?_
  intro w hole x y s t hx hy h
  obtain ⟨u,ax,ay⟩ := common_direction hr hd x y
  obtain ⟨a,e,c,f,g,i,j⟩ := E.detour hw hole hx hy ax ay
  exact edge (edge (edge (edge h f) g) i) j

end TightCayley.Pattern.Layout

namespace TightCayley.Embedding

variable {V H : Type} {G : V → V → Prop} {k d : ℕ}
    [Fintype V] [AddCommGroup H] [Fintype H] (E : Embedding G d H)

theorem visible_connected (hr : Regular G k) (hd : d < 2*k)
    (eq : (Fintype.card H - Fintype.card V) * d = Fintype.card V * (d-k))
    (host : ∀ w : H, Spans (fun s x => x + E.step s) w) : Connected G := by
  have lab : Labels G E.pattern := E.induced
  have hc := E.layout.strict_connected (lab.regular hr)
    (by simpa only [Fintype.card_fin] using hd) (E.independent hr eq) (fun x => host (E.vertex x))
  intro x C init edge
  exact hc x C init (fun {u s v} h e => edge h ((lab u v).mpr ⟨s,e⟩))

end TightCayley.Embedding
