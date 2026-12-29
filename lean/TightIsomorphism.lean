import TightCharts

/-! The triple step of the distinguished matching is a complete invariant
of extensions fixing the input and its direction labels. -/

namespace TightCayley.Pattern.Layout

variable {V D H K : Type} {P : Pattern V D} [AddCommGroup H] [AddCommGroup K]
    (E : P.Layout H) (F : P.Layout K) (B : P.Sides) (a : B.I)

def Fixes (e : H ≃ K) : Prop :=
  (∀ x, e (E.pos x) = F.pos x) ∧ ∀ w s, e (w + E.dir s) = e w + F.dir s

theorem transported {e : H ≃ K} (he : E.Fixes F e) {r u : B.L} (hu : E.Key a r u) :
    F.Key a r u := by
  unfold Key at hu ⊢
  rw [← he.1 u.1,hu,he.2,he.2,he.2,he.1]

theorem wind_eq [Finite V] (hc : P.Connected) (hw : E.Boundary) (hv : F.Boundary)
    {r u : B.L} (h : E.Key a r u) (g : F.Key a r u) :
    E.wind B a hw = F.wind B a hv := by
  refine determined (B.spans a hc r) (E.wind_preserves B a hw) (F.wind_preserves B a hv) ?_
  have e := (E.key_exists B a hw r).unique (E.wind_key B a hw r) h
  have f := (F.key_exists B a hv r).unique (F.wind_key B a hv r) g
  exact e.trans f.symm

theorem coordinates_agree (hw : E.Boundary) (hv : F.Boundary)
    (he : E.wind B a hw = F.wind B a hv) : ∃ e : H ≃ K, E.Fixes F e := by
  let l := Equiv.ofBijective (E.point B a) (E.point_bijective B a hw)
  let m := Equiv.ofBijective (F.point B a) (F.point_bijective B a hv)
  let e := l.symm.trans m
  have base (v : B.L × Fin 3) : e (E.point B a v) = F.point B a v := by
    change m (l.symm (l v)) = m v
    rw [Equiv.symm_apply_apply]
  have pos (w : H) (i : B.I) : e (w + E.dir i.1) = e w + F.dir i.1 := by
    obtain ⟨v,rfl⟩ := (E.point_bijective B a hw).2 w
    rw [← E.point_turn B a hw,base,base,he,F.point_turn B a hv]
  refine ⟨e,?_,?_⟩
  · intro x
    simpa only [E.point_pos,F.point_pos] using base (B.position a x)
  · intro w s
    by_cases hs : B.pos s
    · exact pos w ⟨s,hs⟩
    have h := pos (w + E.dir s) ⟨P.rev s,(B.opp s).mpr hs⟩
    change e (w + E.dir s + E.dir (P.rev s)) = e (w + E.dir s) + F.dir (P.rev s) at h
    rw [E.neg,F.neg,add_neg_cancel_right] at h
    rw [h,neg_add_cancel_right]

theorem endpoint_classification [Finite V] (hc : P.Connected)
    (hw : E.Boundary) (hv : F.Boundary) {r u v : B.L}
    (h : E.Key a r u) (g : F.Key a r v) :
    (∃! e : H ≃ K, E.Fixes F e) ↔ u = v := by
  constructor
  · rintro ⟨e,he,_⟩
    exact (F.key_exists B a hv r).unique (E.transported F B a he h) g
  · rintro rfl
    obtain ⟨e,he⟩ := E.coordinates_agree F B a hw hv (E.wind_eq F B a hc hw hv h g)
    refine ⟨e,he,?_⟩
    intro f hf
    apply Equiv.ext
    refine E.ambient_spans hc hw r.1 a.1 (fun w => f w = e w) ((hf.1 _).trans (he.1 _).symm) ?_
    intro s w hw'
    change f (w + E.dir s) = e (w + E.dir s)
    rw [hf.2,he.2,hw']

end TightCayley.Pattern.Layout
