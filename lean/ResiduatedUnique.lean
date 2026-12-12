import ResiduatedMinimum

/-! Classification of the six-element counterexamples to the converse of Theorem 3. -/
namespace PiciuDanChirtes

def HasSix (α : Type) : Prop :=
  ∃ f : Fin 6 → α, Function.Injective f ∧ Function.Surjective f

/-- An isomorphism in the full signature, including the order. -/
structure Iso {α β : Type} (L : Algebra α) (M : Algebra β) where
  f : α → β
  inj : Function.Injective f
  surj : Function.Surjective f
  le : ∀ x y, M.le (f x) (f y) ↔ L.le x y
  bot : f L.bot = M.bot
  top : f L.top = M.top
  join : ∀ x y, f (L.join x y) = M.join (f x) (f y)
  meet : ∀ x y, f (L.meet x y) = M.meet (f x) (f y)
  mul : ∀ x y, f (L.mul x y) = M.mul (f x) (f y)
  imp : ∀ x y, f (L.imp x y) = M.imp (f x) (f y)

variable {α β : Type} {L : Algebra α} {M : Algebra β}

private theorem exhaust (card : HasSix α) {l : List α}
    (nd : l.Nodup) (len : l.length = 6) (z : α) : z ∈ l := by
  obtain ⟨f, _, onto⟩ := card
  apply Classical.byContradiction
  intro hn
  have sub : z :: l ⊆ (List.finRange 6).map f := by
    intro a _
    obtain ⟨i, rfl⟩ := onto a
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have bound := (List.nodup_cons.mpr ⟨hn, nd⟩).length_le_of_subset sub
  simp [len] at bound

namespace Residuated
variable (h : Residuated L)
include h

/-- An order isomorphism preserving multiplication preserves the rest by uniqueness. -/
private theorem transport (k : Residuated M) (f : α → β)
    (inj : Function.Injective f) (onto : Function.Surjective f)
    (ord : ∀ x y, M.le (f x) (f y) ↔ L.le x y)
    (mul : ∀ x y, f (L.mul x y) = M.mul (f x) (f y)) : Nonempty (Iso L M) := by
  have upper (a b : β) (e : ∀ z, M.le a (f z) ↔ M.le b (f z)) : a = b := by
    obtain ⟨x, rfl⟩ := onto a
    obtain ⟨y, rfl⟩ := onto b
    exact k.antisymm _ _ ((e y).2 (k.refl _)) ((e x).1 (k.refl _))
  have lowerEq (a b : β) (e : ∀ z, M.le (f z) a ↔ M.le (f z) b) : a = b := by
    obtain ⟨x, rfl⟩ := onto a
    obtain ⟨y, rfl⟩ := onto b
    exact k.antisymm _ _ ((e x).1 (k.refl _)) ((e y).2 (k.refl _))
  refine ⟨⟨f, inj, onto, ord, ?_, ?_, ?_, ?_, mul, ?_⟩⟩
  · exact upper _ _ fun z => iff_of_true ((ord _ _).2 (h.bounds z).1) (k.bounds _).1
  · exact lowerEq _ _ fun z => iff_of_true ((ord _ _).2 (h.bounds z).2) (k.bounds _).2
  · intro x y
    apply upper
    intro z
    rw [ord, h.lub, k.lub, ord, ord]
  · intro x y
    apply lowerEq
    intro z
    rw [ord, h.glb, k.glb, ord, ord]
  · intro x y
    apply lowerEq
    intro z
    rw [ord, ← h.adj, ← k.adj, ← mul, ord]

private theorem prodBelow (x y : α) : L.le (L.mul (L.join x y) (L.imp x y)) y :=
  h.split _ _ _ _ (by rw [h.comm]; exact h.mp _ _) (by rw [h.comm]; exact h.lower _ _)

private theorem termBelow (x y : α) :
    L.le (L.mul x (L.imp (L.imp y x) (L.imp x y)))
      (L.meet (L.imp x y) (L.imp y x)) := by
  rw [h.comm]
  apply (h.glb _ _ _).2
  constructor
  · rw [h.comm]
    refine h.trans _ _ _ (h.mono _ _ _ (h.into y x)) ?_
    rw [h.comm]
    exact h.mp _ _
  · exact h.trans _ _ _ (h.lower _ _) (h.into _ _)

/-- If the other residual lies below the join then the meet of the
two residuals lies below y. -/
private theorem cross (eq : ProductMeet L) (x y : α)
    (hs : L.le (L.imp y x) (L.join x y)) :
    L.le (L.meet (L.imp x y) (L.imp y x)) y := by
  rw [← eq x y, h.comm]
  exact h.trans _ _ _ (h.mono _ _ _ hs) (h.prodBelow x y)

private theorem flipJoin (x y : α) : L.join x y = L.join y x := by
  apply h.antisymm <;> exact (h.lub _ _ _).2 (And.symm ((h.lub _ _ _).1 (h.refl _)))

private theorem flipMeet (x y : α) : L.meet x y = L.meet y x := by
  apply h.antisymm <;> exact (h.glb _ _ _).2 (And.symm ((h.glb _ _ _).1 (h.refl _)))

/-- The join of the two residuals must be strictly above the original join. -/
private theorem gap (card : HasSix α) (eq : ProductMeet L) (x y : α)
    (nx : ¬ L.le x y) (ny : ¬ L.le y x)
    (jt : L.join x y ≠ L.top)
    (bad : L.meet x y ≠ L.join (L.mul x (L.imp (L.imp y x) (L.imp x y)))
      (L.mul y (L.imp (L.imp x y) (L.imp y x)))) :
    ¬ L.le (L.join (L.imp x y) (L.imp y x)) (L.join x y) := by
  let r := L.imp x y
  let s := L.imp y x
  let m := L.meet x y
  let j := L.join x y
  intro ht
  have rs : L.le r j ∧ L.le s j := (h.lub _ _ _).1 ht
  have yr : L.le y r := h.into _ _
  have xs : L.le x s := h.into _ _
  have my : L.le (L.meet r s) y := h.cross eq x y rs.2
  have mx : L.le (L.meet r s) x := by
    rw [h.flipMeet]
    exact h.cross eq y x (by rw [h.flipJoin]; exact rs.1)
  apply bad
  change m = L.join (L.mul x (L.imp s r)) (L.mul y (L.imp r s))
  by_cases zero : m = L.bot
  · have bound : L.le (L.meet r s) m := (h.glb _ _ _).2 ⟨mx, my⟩
    apply h.antisymm
    · rw [zero]; exact (h.bounds _).1
    · refine h.trans _ _ _ ((h.lub _ _ _).2 ⟨h.termBelow x y, ?_⟩) bound
      rw [h.flipMeet r s]
      exact h.termBelow y x
  have mm : L.le m x ∧ L.le m y := (h.glb _ _ _).1 (h.refl _)
  have jj : L.le x j ∧ L.le y j := (h.lub _ _ _).1 (h.refl _)
  have tr := h.trans
  have bx := (h.bounds x).1
  have by' := (h.bounds y).1
  have xt := (h.bounds x).2
  have yt := (h.bounds y).2
  have tj : ¬ L.le L.top j := fun e => jt (h.antisymm _ _ (h.bounds _).2 e)
  have nd : [L.bot,m,x,y,j,L.top].Nodup := by
    have xx := h.refl x
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
    grind (splits := 20) only
  have nr : ¬ L.le x r := fun e => nx (h.trans _ _ _ ((h.glb _ _ _).2 ⟨e,xs⟩) my)
  have ns : ¬ L.le y s := fun e => ny (h.trans _ _ _ ((h.glb _ _ _).2 ⟨yr,e⟩) mx)
  have ry : r = y := by
    have mem := exhaust card nd rfl r
    have rr := h.refl r
    simp only [List.mem_cons, List.not_mem_nil] at mem
    grind (splits := 20) only
  have sx : s = x := by
    have mem := exhaust card nd rfl s
    have ss := h.refl s
    simp only [List.mem_cons, List.not_mem_nil] at mem
    grind (splits := 20) only
  rw [sx, ry]
  change m = L.join (L.mul x r) (L.mul y s)
  have e : L.mul s r = L.meet s r := eq y x
  rw [sx, ry] at e
  rw [ry, sx, h.comm y x, e]
  exact h.antisymm _ _ ((h.lub m m _).1 (h.refl _)).1
    ((h.lub m m _).2 ⟨h.refl _, h.refl _⟩)

/-- The failing pair determines the entire order and the two critical products. -/
private theorem shape (card : HasSix α) (eq : ProductMeet L) (bad : ¬ Combined L) :
    ∃ x y j d : α, [L.bot,x,y,j,d,L.top].Nodup ∧
      ¬ L.le x y ∧ ¬ L.le y x ∧ L.le x j ∧ L.le y j ∧ L.le j d ∧
      L.mul d d = d ∧ L.mul j d = L.bot := by
  unfold Combined at bad
  obtain ⟨x, hx⟩ := Classical.not_forall.mp bad
  obtain ⟨y, fail⟩ := Classical.not_forall.mp hx
  let r := L.imp x y
  let s := L.imp y x
  let j := L.join x y
  let d := L.join r s
  have dt : d ≠ L.top := fun e => fail (h.combined_of_cover _ _ e)
  have rt : r ≠ L.top := fun e => dt (h.join_top _ _ (.inl e))
  have st : s ≠ L.top := fun e => dt (h.join_top _ _ (.inr e))
  have nx : ¬ L.le x y := fun e => rt (h.of_le _ _ e)
  have ny : ¬ L.le y x := fun e => st (h.of_le _ _ e)
  have xs : L.le x s := h.into _ _
  have yr : L.le y r := h.into _ _
  have jj : L.le x j ∧ L.le y j := (h.lub _ _ _).1 (h.refl _)
  have dd : L.le r d ∧ L.le s d := (h.lub _ _ _).1 (h.refl _)
  have jd : L.le j d :=
    (h.lub _ _ _).2 ⟨h.trans _ _ _ xs dd.2, h.trans _ _ _ yr dd.1⟩
  have td : ¬ L.le L.top d := fun e => dt (h.antisymm _ _ (h.bounds _).2 e)
  have jt : j ≠ L.top := fun e => td (e ▸ jd)
  have dj : ¬ L.le d j := h.gap card eq x y nx ny jt fail
  have bx := (h.bounds x).1
  have by' := (h.bounds y).1
  have bj := (h.bounds j).1
  have xx := h.refl x
  have jx : ¬ L.le j x := fun e => ny (h.trans _ _ _ jj.2 e)
  have nd : [L.bot,x,y,j,d,L.top].Nodup := by
    have bd := (h.bounds d).1
    have xt := (h.bounds x).2
    have yt := (h.bounds y).2
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
    grind (splits := 20) only
  have casesBelow (z : α) (zt : z ≠ L.top) : L.le z j ∨ z = d := by
    have mem := exhaust card nd rfl z
    have jrefl := h.refl j
    simp only [List.mem_cons, List.not_mem_nil] at mem
    grind only
  have both : r = d ∧ s = d := by
    rcases casesBelow r rt with rj|rd <;> rcases casesBelow s st with sj|sd
    · exact False.elim (dj ((h.lub _ _ _).2 ⟨rj,sj⟩))
    · have ys : L.le y s := sd.symm ▸ h.trans _ _ _ jj.2 jd
      have a := h.cross eq y x (by rw [h.flipJoin]; exact rj)
      exact False.elim (ny (h.trans _ _ _ ((h.glb _ _ _).2 ⟨ys,yr⟩) a))
    · have xr : L.le x r := rd.symm ▸ h.trans _ _ _ jj.1 jd
      exact False.elim (nx (h.trans _ _ _ ((h.glb _ _ _).2 ⟨xr,xs⟩) (h.cross eq x y sj)))
    · exact ⟨rd,sd⟩
  refine ⟨x,y,j,d,nd,nx,ny,jj.1,jj.2,jd,?_,?_⟩
  · have e : L.mul r s = L.meet r s := eq _ _
    rw [both.1, both.2] at e
    rw [e]
    exact h.antisymm _ _ ((h.glb _ _ _).1 (h.refl _)).1
      ((h.glb _ _ _).2 ⟨h.refl _, h.refl _⟩)
  · have zero : L.meet x y = L.bot := by
      have mm := (h.glb x y _).1 (h.refl _)
      have xd := h.trans _ _ _ jj.1 jd
      have xt := (h.bounds x).2
      have mem := exhaust card nd rfl (L.meet x y)
      simp only [List.mem_cons, List.not_mem_nil] at mem
      have xy (z : α) (xz : L.le x z) : ¬ L.le z y := fun zy => nx (h.trans _ _ _ xz zy)
      have nj := xy j jj.1
      have nd' := xy d xd
      have nt := xy _ xt
      grind only
    rw [← zero]
    apply h.antisymm
    · apply (h.glb _ _ _).2
      constructor
      · rw [← both.2]
        change L.le (L.mul (L.join x y) s) x
        rw [h.flipJoin]
        exact h.prodBelow y x
      · rw [← both.1]; exact h.prodBelow x y
    · rw [zero]; exact (h.bounds _).1

private theorem inverseTransport (k : Residuated M) (g : β → α)
    (inj : Function.Injective g) (onto : Function.Surjective g)
    (ord : ∀ i u, L.le (g i) (g u) ↔ M.le i u)
    (mul : ∀ i u, L.mul (g i) (g u) = g (M.mul i u)) : Nonempty (Iso L M) := by
  let f : α → β := fun a => Classical.choose (onto a)
  have gf (a : α) : g (f a) = a := Classical.choose_spec (onto a)
  have fi : Function.Injective f := fun a b e => (gf a).symm.trans ((congrArg g e).trans (gf b))
  have fo : Function.Surjective f := fun i => ⟨g i, inj (gf (g i))⟩
  apply h.transport k f fi fo
  · intro x y
    rw [← ord, gf, gf]
  · intro x y
    apply inj
    rw [gf, ← mul, gf, gf]

open Six

private theorem matchOrder (g : E → α) (inj : Function.Injective g)
    (b : g 0 = L.bot) (t : g 5 = L.top)
    (nx : ¬ L.le (g 1) (g 2)) (ny : ¬ L.le (g 2) (g 1))
    (xj : L.le (g 1) (g 3)) (yj : L.le (g 2) (g 3)) (jd : L.le (g 3) (g 4)) :
    ∀ i u, L.le (g i) (g u) ↔ below i u := by
  have forward : ∀ i u, below i u → L.le (g i) (g u) := by
    have pairs : ∀ i u : E, below i u → i = 0 ∨ u = 5 ∨ i = u ∨
        (i = 1 ∧ u = 3) ∨ (i = 2 ∧ u = 3) ∨ (i = 3 ∧ u = 4) ∨
        (i = 1 ∧ u = 4) ∨ (i = 2 ∧ u = 4) := by decide +kernel
    intro i u iu
    rcases pairs i u iu with rfl|rfl|rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [b]; exact (h.bounds _).1
    · rw [t]; exact (h.bounds _).2
    · exact h.refl _
    · exact xj
    · exact yj
    · exact jd
    · exact h.trans _ _ _ xj jd
    · exact h.trans _ _ _ yj jd
  have pairs : ∀ i u : E, below i u ∨ below u i ∨ (i = 1 ∧ u = 2) ∨ (i = 2 ∧ u = 1) :=
    by decide +kernel
  intro i u
  refine ⟨fun e => ?_, forward i u⟩
  rcases pairs i u with iu|ui|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact iu
  · have same := inj (h.antisymm _ _ e (forward _ _ ui))
    rw [same]
    exact Six.laws.refl _
  · exact False.elim (nx e)
  · exact False.elim (ny e)

private theorem matchMul (g : E → α) (ord : ∀ i u, L.le (g i) (g u) ↔ below i u)
    (b : g 0 = L.bot) (t : g 5 = L.top)
    (dd : L.mul (g 4) (g 4) = g 4) (jd : L.mul (g 3) (g 4) = L.bot) :
    ∀ i u, L.mul (g i) (g u) = g (exampleL.mul i u) := by
  have zero (i u : E) (ij : below i 3) (ud : below u 4) : L.mul (g i) (g u) = g 0 := by
    rw [b]
    apply h.antisymm _ _ _ (h.bounds _).1
    rw [← jd]
    refine h.trans _ _ _ (h.mono _ _ _ ((ord _ _).2 ij)) ?_
    rw [h.comm (g 3) (g u), h.comm (g 3) (g 4)]
    exact h.mono _ _ _ ((ord _ _).2 ud)
  have small : ∀ i u : E, i ≠ 5 → u ≠ 5 → ¬ (i = 4 ∧ u = 4) →
      (below i 3 ∧ below u 4) ∨ (below u 3 ∧ below i 4) := by decide +kernel
  intro i u
  change L.mul (g i) (g u) =
    g (if i = 5 then u else if u = 5 then i else if i = 4 ∧ u = 4 then 4 else 0)
  by_cases hi : i = 5
  · rw [ite_eq_left hi, hi, t, (h.unit _).2]
  rw [ite_eq_right hi]
  by_cases hu : u = 5
  · rw [ite_eq_left hu, hu, t, (h.unit _).1]
  rw [ite_eq_right hu]
  by_cases both : i = 4 ∧ u = 4
  · rw [ite_eq_left both, both.1, both.2, dd]
  rw [ite_eq_right both]
  rcases small i u hi hu both with ⟨ij,ud⟩|⟨uj,id⟩
  · exact zero i u ij ud
  · rw [h.comm]; exact zero u i uj id

/-- Every six-element counterexample is isomorphic to the specified example. -/
theorem unique_six (card : HasSix α) (eq : ProductMeet L) (bad : ¬ Combined L) :
    Nonempty (Iso L Six.exampleL) := by
  obtain ⟨x,y,j,d,nd,nx,ny,xj,yj,jd,dd,zero⟩ := h.shape card eq bad
  let g : E → α := fun i => [L.bot,x,y,j,d,L.top].get i
  have inj : Function.Injective g := by
    intro i u e
    exact Fin.ext (nd.getElem_inj.mp e)
  have onto : Function.Surjective g := fun z => List.mem_iff_get.mp (exhaust card nd rfl z)
  have ord := h.matchOrder g inj rfl rfl nx ny xj yj jd
  exact h.inverseTransport Six.laws g inj onto ord (h.matchMul g ord rfl rfl dd zero)

end Residuated
end PiciuDanChirtes
