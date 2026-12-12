import Residuated

/-! A lower bound independent of the search for the example. -/
namespace PiciuDanChirtes
namespace Residuated

variable {α : Type} {L : Algebra α} (h : Residuated L)
include h

theorem mono (u v x : α) (huv : L.le u v) : L.le (L.mul u x) (L.mul v x) :=
  (h.adj _ _ _).2 (h.trans _ _ _ huv ((h.adj v x _).1 (h.refl _)))

theorem lower (u v : α) : L.le (L.mul u v) v := by
  have a := h.mono u L.top v (h.bounds u).2
  rwa [(h.unit v).2] at a

theorem into (x y : α) : L.le y (L.imp x y) :=
  (h.adj _ _ _).1 (by rw [h.comm]; exact h.lower _ _)

theorem mp (x y : α) : L.le (L.mul (L.imp x y) x) y :=
  (h.adj _ _ _).2 (h.refl _)

theorem split (a b t z : α) (ha : L.le (L.mul a t) z)
    (hb : L.le (L.mul b t) z) : L.le (L.mul (L.join a b) t) z :=
  (h.adj _ _ _).2 ((h.lub _ _ _).2 ⟨(h.adj _ _ _).1 ha, (h.adj _ _ _).1 hb⟩)

theorem cover (a b : α) (hab : L.join a b = L.top) : L.imp b a = a := by
  apply h.antisymm _ _ _ (h.into b a)
  have ha := h.lower (L.imp b a) a
  have hb := h.mp b a
  rw [h.comm] at ha hb
  have u := h.split a b _ a ha hb
  rwa [hab, (h.unit _).2] at u

theorem combined_of_cover (x y : α) (hp : L.join (L.imp x y) (L.imp y x) = L.top) :
    L.meet x y = L.join (L.mul x (L.imp (L.imp y x) (L.imp x y)))
      (L.mul y (L.imp (L.imp x y) (L.imp y x))) := by
  have flip : L.join (L.imp y x) (L.imp x y) = L.top := by
    apply h.antisymm _ _ (h.bounds _).2
    rw [← hp]
    exact (h.lub _ _ _).2 (And.symm ((h.lub _ _ _).1 (h.refl _)))
  rw [h.cover _ _ hp, h.cover _ _ flip, h.comm x, h.comm y]
  apply h.antisymm
  · have ha := (h.glb x y _).1 (h.refl _)
    have hb := (h.lub (L.mul (L.imp x y) x) (L.mul (L.imp y x) y) _).1 (h.refl _)
    have aux (a b t z : α) (h₁ : L.le a b) (h₂ : L.le (L.mul t b) z) :
        L.le (L.mul t a) z := by
      rw [h.comm] at h₂ ⊢
      exact h.trans _ _ _ (h.mono _ _ _ h₁) h₂
    have v := h.split _ _ _ _ (aux _ _ _ _ ha.1 hb.1) (aux _ _ _ _ ha.2 hb.2)
    rwa [hp, (h.unit _).2] at v
  · exact (h.lub _ _ _).2 ⟨(h.glb _ _ _).2 ⟨h.lower _ _, h.mp x y⟩,
      (h.glb _ _ _).2 ⟨h.mp y x, h.lower _ _⟩⟩

theorem of_le (x y : α) (hxy : L.le x y) : L.imp x y = L.top := by
  apply h.antisymm _ _ (h.bounds _).2
  apply (h.adj _ _ _).1
  rwa [(h.unit _).2]

theorem join_top (a b : α) (ha : a = L.top ∨ b = L.top) : L.join a b = L.top := by
  apply h.antisymm _ _ (h.bounds _).2
  have e := (h.lub a b _).1 (h.refl _)
  rcases ha with ha|ha
  · exact ha ▸ e.1
  · exact ha ▸ e.2

/-- A failing pair forces six distinct elements, including at least one
residual outside the meet, the two inputs, the join and the top. -/
theorem minimum (eq : ProductMeet L) (bad : ¬ Combined L) :
    ∃ a b c d e f : α, [a,b,c,d,e,f].Nodup := by
  unfold Combined at bad
  obtain ⟨x, hx⟩ := Classical.not_forall.mp bad
  obtain ⟨y, hxy⟩ := Classical.not_forall.mp hx
  let r := L.imp x y
  let s := L.imp y x
  let m := L.meet x y
  let j := L.join x y
  have nc : L.join r s ≠ L.top := fun he => hxy (h.combined_of_cover _ _ he)
  have rt : r ≠ L.top := fun he => nc (h.join_top _ _ (.inl he))
  have st : s ≠ L.top := fun he => nc (h.join_top _ _ (.inr he))
  have nx : ¬ L.le x y := fun he => rt (h.of_le _ _ he)
  have ny : ¬ L.le y x := fun he => st (h.of_le _ _ he)
  have jm : L.le m x ∧ L.le m y := (h.glb x y _).1 (h.refl _)
  have jj : L.le x j ∧ L.le y j := (h.lub x y _).1 (h.refl _)
  have yr : L.le y r := h.into _ _
  have xs : L.le x s := h.into _ _
  have jt : j ≠ L.top := by
    intro he
    have rs := (h.lub r s _).1 (h.refl _)
    have u : L.le j (L.join r s) :=
      (h.lub _ _ _).2 ⟨h.trans _ _ _ xs rs.2, h.trans _ _ _ yr rs.1⟩
    rw [he] at u
    exact nc (h.antisymm _ _ (h.bounds _).2 u)
  have five : [m,x,y,j,L.top].Nodup := by
    have rx := h.refl x
    have nmx : ¬ L.le x m := fun he => nx (h.trans _ _ _ he jm.2)
    have xt := (h.bounds x).2
    have yt := (h.bounds y).2
    have tj := (h.bounds j).2
    have nj : ¬ L.le L.top j := fun e => jt (h.antisymm _ _ tj e)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
    grind
  apply Classical.byContradiction
  intro hs
  have mem (z : α) : z ∈ [m,x,y,j,L.top] := by
    apply Classical.byContradiction
    intro hn
    exact hs ⟨z,m,x,y,j,L.top,List.nodup_cons.mpr ⟨hn,five⟩⟩
  have rc : r = y ∨ r = j := by
    have hr := mem r
    have nr : ¬ L.le r x := fun e => ny (h.trans _ _ _ yr e)
    have rr := h.refl r
    simp only [List.mem_cons, List.not_mem_nil] at hr
    grind
  have sc : s = x ∨ s = j := by
    have hs' := mem s
    have ns : ¬ L.le s y := fun e => nx (h.trans _ _ _ xs e)
    have ss := h.refl s
    simp only [List.mem_cons, List.not_mem_nil] at hs'
    grind
  have pr : L.le (L.mul r x) y := h.mp _ _
  have ps : L.le (L.mul s y) x := h.mp _ _
  have e : L.mul r s = L.meet r s := eq _ _
  rcases rc with ry|rj <;> rcases sc with sx|sj
  · apply hxy
    change m = L.join (L.mul x (L.imp s r)) (L.mul y (L.imp r s))
    rw [sx, ry]
    change m = L.join (L.mul x r) (L.mul y s)
    rw [ry, sx, h.comm y x]
    have e' : L.mul s r = L.meet s r := eq y x
    rw [sx, ry] at e'
    rw [e']
    exact h.antisymm _ _ ((h.lub m m _).1 (h.refl _)).1
      ((h.lub m m _).2 ⟨h.refl _, h.refl _⟩)
  · apply ny
    rw [ry, sj, h.comm] at e
    rw [sj, e] at ps
    exact h.trans _ _ _ ((h.glb _ _ _).2 ⟨h.refl _, jj.2⟩) ps
  · apply nx
    rw [rj, sx] at e
    rw [rj, e] at pr
    exact h.trans _ _ _ ((h.glb _ _ _).2 ⟨jj.1, h.refl _⟩) pr
  · apply nx
    rw [rj, sj] at e
    rw [rj, h.comm] at pr
    have u := h.lower j y
    rw [h.comm] at u
    have v := h.split x y j y pr u
    change L.le (L.mul j j) y at v
    rw [e] at v
    exact h.trans _ _ _ ((h.glb _ _ _).2 ⟨jj.1, jj.1⟩) v

end Residuated
end PiciuDanChirtes
