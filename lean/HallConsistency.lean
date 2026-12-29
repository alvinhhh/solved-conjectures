import HallJumps

/-! A digit at a step-branching level depends only on the preceding
free digits and the coset of the complementary coordinate. -/

namespace HallShift.Chart

open scoped Classical

variable {P Q I : Type} {n p : ℕ} [AddCommGroup P] [Fintype P]
    (d : Chart P n p) (a : I → P × Q)

abbrev Table := Q → d.Address a → P

def Selects (T : d.Table a) (B : Set (P × Q)) : Prop :=
  ∀ y t, (T y t,y) ∈ B ∧ d.addr a (T y t) = t

def Coherent (T : d.Table a) [AddCommGroup Q] : Prop :=
  ∀ i, d.active a i → ∀ y z t u, y - z ∈ d.jumps a i →
    d.cut a i t = d.cut a i u → d.read (T y t) i = d.read (T z u) i

variable [AddCommGroup Q] [Fintype Q] [Fintype I] [NeZero p]
    {a : I → P × Q} {B : Set (P × Q)}
    (cop : (Fintype.card P).Coprime (Fintype.card Q))
    (size : Fintype.card I ∣ Fintype.card P)

include cop size

theorem choose_table (h : Code a B) : ∃ T, d.Selects a T B := by
  have q (y : Q) (t : d.Address a) : ∃ x, (x,y) ∈ B ∧ d.addr a x = t := by
    obtain ⟨x,hx⟩ := (d.saturated cop size h y).2.surjective t
    exact ⟨x.val,x.property,hx⟩
  exact ⟨fun y t => (q y t).choose,fun y t => (q y t).choose_spec⟩

theorem coherence (h : Code a B) {T : d.Table a} (sel : d.Selects a T B) :
    d.Coherent a T := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi
    have lower (y z : Q) (t u : d.Address a) (ew : y - z ∈ d.jumps a i)
        (ec : d.cut a i t = d.cut a i u) : Before d.read i (T y t) (T z u) := by
      intro j hj
      by_cases red : d.active a j
      · apply ih j hj red y z t u (d.jump_mono a hj.le ew)
        funext k
        exact congrFun ec ⟨k.val,k.property.trans hj⟩
      · let b : d.Blue a := ⟨j,red⟩
        have hy : d.read (T y t) j = t b := congrFun (sel y t).2 b
        have hz : d.read (T z u) j = u b := congrFun (sel z u).2 b
        rw [hy,hz]
        exact congrFun ec ⟨b,hj⟩
    have invariant (t : d.Address a) :
        d.jumps a i ≤ periods (fun y => d.read (T y t) i) := by
      apply d.jump_le a (d.necessity cop size h).surjective ⟨i,hi⟩
      intro r s hs y z he
      have pre := lower y z t t (he.symm ▸ d.jump_mem a hs.1) rfl
      by_contra ne
      exact d.clash cop size h hs ⟨pre,ne⟩ (sel y t).1 (sel z t).1
        (l := 1) (by rw [one_smul,he])
    intro y z t u ew ec
    have eq : d.read (T y t) i = d.read (T z t) i := invariant t ew y z rfl
    rw [eq]
    obtain ⟨r,s,hs⟩ := hi
    have pre := lower z z t u (by rw [sub_self]; exact (d.jumps a i).zero_mem) ec
    by_contra ne
    exact d.clash cop size h hs ⟨pre,ne⟩ (sel z t).1 (sel z u).1
      (l := 0) (by rw [zero_smul,sub_self])

end HallShift.Chart
