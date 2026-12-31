import PrimaryTri

/-! The obstruction to transitivity for proper nontrivial groups in degree three. -/

namespace PrimaryTrans

open Tri

namespace TriObstruction

private def ab := tab b a c
private def bc := tab a c b
private def ac := tab c b a
private def rot := tab b c a
private def rev := tab c a b

private def Covers (p q r : Tri) : Prop := ∀ i, i = p ∨ i = q ∨ i = r

private def Chain (x : Tri → Tri) (p q r : Tri) : Prop :=
  x p = p ∧ x q = p ∧ x r = q

/-- An intertwiner between chains either matches all three levels or
sends both lower levels to the fixed point. -/
private theorem factor {x y u s : Tri → Tri} {p q r P Q R : Tri}
    (src : Covers p q r) (dst : Covers P Q R)
    (hx : Chain x p q r) (hy : Chain y P Q R)
    (hs : s p = P ∧ s q = Q ∧ s r = R)
    (e : ∀ i, u (x i) = y (u i)) :
    u = s ∨ (u r = P ∨ u r = Q) ∧ u q = P ∧ u p = P := by
  have eq := e r
  have ep := e q
  rw [hx.2.2] at eq
  rw [hx.2.1] at ep
  rcases dst (u r) with h | h | h
  · rw [h, hy.1] at eq
    rw [eq, hy.1] at ep
    exact .inr ⟨.inl h, eq, ep⟩
  · rw [h, hy.2.1] at eq
    rw [eq, hy.1] at ep
    exact .inr ⟨.inr h, eq, ep⟩
  · rw [h, hy.2.2] at eq
    rw [eq, hy.2.1] at ep
    left
    funext i
    rcases src i with hi | hi | hi
    · rw [hi]; exact ep.trans hs.1.symm
    · rw [hi]; exact eq.trans hs.2.1.symm
    · rw [hi]; exact h.trans hs.2.2.symm

variable {G : Family Tri}

/-- In an edge between these chains, one factor must be the swap of
coordinates. A product of two factors that lower the top would skip
the middle level. -/
private theorem edge_swap {t x y : Tri → Tri} (H : GroupOn G)
    (ht : ¬ Inj t) (edge : Edge G t x y)
    (s : Tri → Tri) (inv : ∀ i, s (s i) = i)
    (p q r P Q R : Tri) (src : Covers p q r) (dst : Covers P Q R)
    (ne : p ≠ q) (hx : Chain x p q r) (hy : Chain y P Q R)
    (hs : s p = P ∧ s q = Q ∧ s r = R) : G s := by
  obtain ⟨u, v, wu, wv, rfl, rfl⟩ := edge
  have inj : Inj s := by
    intro i j e
    exact (inv i).symm.trans ((congrArg s e).trans (inv j))
  have back : s P = p ∧ s Q = q ∧ s R = r := by
    rw [← hs.1, ← hs.2.1, ← hs.2.2]
    exact ⟨inv p, inv q, inv r⟩
  rcases factor (u := u) src dst hx hy hs (fun _ => rfl) with hu | hu
  · rw [hu] at wu
    exact (wu.unit_or H ht).resolve_right (fun hn => hn inj)
  rcases factor (u := v) dst src hy hx back (fun _ => rfl) with hv | hv
  · rw [hv] at wv
    exact (wv.unit_or H ht).resolve_right (fun hn => hn inj)
  have top : v (u r) = q := hx.2.2
  apply False.elim
  apply ne
  rcases hu.1 with h | h
  · rw [h, hv.2.2] at top
    exact top
  · rw [h, hv.2.1] at top
    exact top

/-- Two factorizations with a common reverse product give the edge
to which the chain argument applies. -/
private theorem joinEdges {t l m n k : Tri → Tri} (h : Good G)
    (wl : Word G t l) (wm : Word G t m) (wn : Word G t n) (wk : Word G t k)
    (mid : m ⋆ₚ l = k ⋆ₚ n) : Edge G t (l ⋆ₚ m) (n ⋆ₚ k) :=
  h t _ (m ⋆ₚ l) _ ⟨l, m, wl, wm, rfl, rfl⟩ ⟨k, n, wk, wn, mid.symm, rfl⟩

private theorem ac_ab (H : GroupOn G) (h : Good G) (hg : G ac) : G ab := by
  let t := tab a a b
  have ht : ¬ Inj t := fun hi => (by decide : a ≠ b) (@hi a b rfl)
  have w : Word G t t := .letter
  have v := (Word.perm hg).append w
  have edge := joinEdges h w (v.append v) w v (by funext i; cases i <;> rfl)
  exact edge_swap H ht edge ab (by intro i; cases i <;> rfl) a b c b a c
    (by intro i; cases i <;> decide) (by intro i; cases i <;> decide)
    (by decide) ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩

private theorem ab_bc (H : GroupOn G) (h : Good G) (hg : G ab) : G bc := by
  let t := tab c b b
  have ht : ¬ Inj t := fun hi => (by decide : b ≠ c) (@hi b c rfl)
  have w : Word G t t := .letter
  have v := (Word.perm hg).append w
  have edge := joinEdges h w (v.append v) w v (by funext i; cases i <;> rfl)
  exact edge_swap H ht edge bc (by intro i; cases i <;> rfl) b c a c b a
    (by intro i; cases i <;> decide) (by intro i; cases i <;> decide)
    (by decide) ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩

private theorem bc_ac (H : GroupOn G) (h : Good G) (hg : G bc) : G ac := by
  let t := tab c a c
  have ht : ¬ Inj t := fun hi => (by decide : a ≠ c) (@hi a c rfl)
  have w : Word G t t := .letter
  have v := (Word.perm hg).append w
  have edge := joinEdges h w (v.append v) w v (by funext i; cases i <;> rfl)
  exact edge_swap H ht edge ac (by intro i; cases i <;> rfl) c a b a c b
    (by intro i; cases i <;> decide) (by intro i; cases i <;> decide)
    (by decide) ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩

private theorem rot_bc (H : GroupOn G) (h : Good G) (hg : G rot) : G bc := by
  let t := tab a a b
  have ht : ¬ Inj t := fun hi => (by decide : a ≠ b) (@hi a b rfl)
  have w : Word G t t := .letter
  have v := (Word.perm hg).append w
  have sq : Word G t (rot ⋆ₚ rot) := .perm (H.comp hg hg)
  have edge := joinEdges h w v v ((sq.append w).append sq) (by funext i; cases i <;> rfl)
  exact edge_swap H ht edge bc (by intro i; cases i <;> rfl) a b c a c b
    (by intro i; cases i <;> decide) (by intro i; cases i <;> decide)
    (by decide) ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩

private theorem permutations (f : Tri → Tri) (hf : Inj f) :
    f = id ∨ f = ab ∨ f = bc ∨ f = ac ∨ f = rot ∨ f = rev := by
  have h₁ : f a ≠ f b := fun e => (by decide : a ≠ b) (hf e)
  have h₂ : f a ≠ f c := fun e => (by decide : a ≠ c) (hf e)
  have h₃ : f b ≠ f c := fun e => (by decide : b ≠ c) (hf e)
  rw [← tab_eta f]
  revert h₁ h₂ h₃
  generalize f a = i, f b = j, f c = k
  intro h₁ h₂ h₃
  cases i <;> cases j <;> cases k <;>
    first
    | exact False.elim (h₁ rfl)
    | exact False.elim (h₂ rfl)
    | exact False.elim (h₃ rfl)
    | exact .inl (tab_eta (@id Tri))
    | exact .inr (.inl rfl)
    | exact .inr (.inr (.inl rfl))
    | exact .inr (.inr (.inr (.inl rfl)))
    | exact .inr (.inr (.inr (.inr (.inl rfl))))
    | exact .inr (.inr (.inr (.inr (.inr rfl))))

private theorem full_of_ac (H : GroupOn G) (h : Good G) (hg : G ac) : Full G := by
  have hab := ac_ab H h hg
  have hbc := ab_bc H h hab
  have hr : ab ⋆ₚ ac = rot := by funext i; cases i <;> rfl
  have hs : ac ⋆ₚ ab = rev := by funext i; cases i <;> rfl
  intro f g hm
  have hf : Inj f := by
    intro i j e
    exact (hm.1 i).symm.trans ((congrArg g e).trans (hm.1 j))
  rcases permutations f hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact H.one
  · exact hab
  · exact hbc
  · exact hg
  · rw [← hr]
    exact H.comp hab hg
  · rw [← hs]
    exact H.comp hg hab

private theorem necessary (H : GroupOn G) (h : Good G) : Trivial G ∨ Full G := by
  by_cases hg : G ac
  · exact .inr (full_of_ac H h hg)
  left
  intro f hf
  rcases permutations f (H.inj hf) with e | rfl | rfl | rfl | rfl | rfl
  · exact e
  · exact False.elim (hg (bc_ac H h (ab_bc H h hf)))
  · exact False.elim (hg (bc_ac H h hf))
  · exact False.elim (hg hf)
  · exact False.elim (hg (bc_ac H h (rot_bc H h hf)))
  · have sq : rev ⋆ₚ rev = rot := by funext i; cases i <;> rfl
    have hr := H.comp hf hf
    rw [sq] at hr
    exact False.elim (hg (bc_ac H h (rot_bc H h hr)))

end TriObstruction

theorem tri_good_necessary {G : Family Tri} (H : GroupOn G) (h : Good G) :
    Trivial G ∨ Full G :=
  TriObstruction.necessary H h

end PrimaryTrans
