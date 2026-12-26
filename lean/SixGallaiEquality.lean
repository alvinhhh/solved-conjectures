import SixGallaiWeighted
import SixGallaiCliques

/-! Equality on a monochromatic cut. A single-vertex cover in a saturated
side leaves a triangle-free graph in which the retained endpoint sees every
remaining colour. Two such sides would give a two-coloured six-clique. -/
namespace SixGallai
open Finset
variable {V C : Type*} {col : V → V → C} {U A Z T W : Finset V}
  {K S L : Finset C} {r c : C}

def Edge (col : V → V → C) (A : Finset V) (r : C) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ col x y = r

variable [DecidableEq V]

def OneCover (col : V → V → C) (A : Finset V) (r : C) : Prop :=
  ∃ z ∈ A, ¬ Edge col (A.erase z) r

theorem Cut.left (cut : Cut col U A Z r) : A ⊆ U := by
  rw [← cut.2.2.2.1]
  exact subset_union_left

theorem Cut.right (cut : Cut col U A Z r) : Z ⊆ U := by
  rw [← cut.2.2.2.1]
  exact subset_union_right

theorem Cut.reverse (cut : Cut col U A Z r) (sym : Symm col) : Cut col U Z A r :=
  ⟨cut.2.1, cut.1, cut.2.2.1.symm, (union_comm _ _).trans cut.2.2.2.1,
    fun x hx y hy => (sym x y).trans (cut.2.2.2.2 y hy x hx)⟩

theorem Cut.order (cut : Cut col U A Z r) : U.card = A.card + Z.card := by
  rw [← cut.2.2.2.1, card_union_of_disjoint cut.2.2.1]

theorem Cut.used (cut : Cut col U A Z r) (pal : Palette col U K) : r ∈ K := by
  obtain ⟨x, hx⟩ := cut.1
  obtain ⟨y, hy⟩ := cut.2.1
  have xy : x ≠ y := by
    rintro rfl
    exact disjoint_left.mp cut.2.2.1 hx hy
  rw [← cut.2.2.2.2 x hx y hy]
  exact pal x (cut.left hx) y (cut.right hy) xy

theorem Cut.triangle (cut : Cut col U A Z r) (e : Edge col A r) : Triangle col U r := by
  obtain ⟨x, hx, y, hy, xy, hxy⟩ := e
  obtain ⟨z, hz⟩ := cut.2.1
  have out := disjoint_left.mp cut.2.2.1.symm hz
  exact ⟨x, cut.left hx, y, cut.left hy, z, cut.right hz, xy,
    fun h => out (h ▸ hx), fun h => out (h ▸ hy), hxy,
    cut.2.2.2.2 x hx z hz, cut.2.2.2.2 y hy z hz⟩

theorem Cut.sum_le (cut : Cut col U A Z r) (sym : Symm col) (adm : Admissible col U)
    (t : T ⊆ A) (w : W ⊆ Z) (mem : r ∈ L) (small : L.card ≤ 2)
    (pt : Palette col T L) (pw : Palette col W L) : T.card + W.card ≤ 5 :=
  joined_pair adm (Subset.trans t cut.left) (Subset.trans w cut.right)
    (Disjoint.mono t w cut.2.2.1)
    (fun x hx y hy => cut.2.2.2.2 x (t hx) y (w hy))
    (fun x hx y hy => (cut.reverse sym).2.2.2.2 x (w hx) y (t hy)) mem small pt pw

theorem Palette.add_vertex (p : Palette col T L) (sym : Symm col) {a : V}
    (link : ∀ b ∈ T, col a b ∈ L) : Palette col (insert a T) L := by
  intro x hx y hy xy
  rcases mem_insert.mp hx with rfl | mx <;> rcases mem_insert.mp hy with rfl | my
  · contradiction
  · exact link _ my
  · rw [sym]; exact link _ mx
  · exact p x mx y my xy

theorem palette_pair (sym : Symm col) {x y : V} (used : col x y ∈ L) :
    Palette col {x,y} L := by
  intro a ha b hb ab
  have rev : col y x ∈ L := by rwa [sym]
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | contradiction | assumption

variable [DecidableEq C]

def PairThree (col : V → V → C) (A : Finset V) (r c : C) : Prop :=
  ∃ T ⊆ A, T.card = 3 ∧ Palette col T {r,c}

theorem Cut.incompatible (cut : Cut col U A Z r) (sym : Symm col)
    (adm : Admissible col U) (a : PairThree col A r c) (z : PairThree col Z r c) : False := by
  obtain ⟨T, t, nt, pt⟩ := a
  obtain ⟨W, w, nw, pw⟩ := z
  have := cut.sum_le sym adm t w (mem_insert_self r {c}) card_le_two pt pw
  omega

/-- An incident edge of each of two distinct colours gives a two-coloured triangle. -/
theorem fork (sym : Symm col) (g : Gallai col A)
    {x y z : V} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (xy : x ≠ y) (xz : x ≠ z) (e : col x y = r) (f : col x z = c) (rc : r ≠ c) :
    PairThree col A r c := by
  have yz : y ≠ z := by
    rintro rfl
    exact rc (e.symm.trans f)
  have edge : col y z ∈ ({r,c} : Finset C) := by
    rcases g x hx y hy z hz xy xz yz with h | h | h
    · exact False.elim (rc (e.symm.trans (h.trans f)))
    · exact mem_insert.mpr (Or.inl (h.symm.trans e))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (h.symm.trans f)))
  refine ⟨{x,y,z}, ?_, card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩,
    (palette_pair sym edge).add_vertex sym ?_⟩
  · intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  · intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact mem_insert.mpr (Or.inl e)
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr f))

/-- In the one-vertex equality case the retained endpoint sees the entire smaller palette. -/
theorem saturated_side (sym : Symm col) (g : Gallai col A) (sp : Splits col A)
    (pal : Palette col A K) (only : ∀ d, Triangle col A d → d = r)
    (edge : Edge col A r) (cover : OneCover col A r)
    (size : A.card = B (K.erase r).card + 1) (hc : c ∈ K.erase r) :
    PairThree col A r c := by
  obtain ⟨z, hz, clean⟩ := cover
  have sub : A.erase z ⊆ A := erase_subset _ _
  have pal' : Palette col (A.erase z) (K.erase r) := by
    intro x hx y hy xy
    exact mem_erase.mpr ⟨fun e => clean ⟨x, hx, y, hy, xy, e⟩,
      pal x (sub hx) y (sub hy) xy⟩
  have nt : NoMono col (A.erase z) := by
    intro d tri
    have e := only d (tri.extend sub)
    exact (mem_erase.mp (tri.used pal')).1 e
  have eq : (A.erase z).card = B (K.erase r).card := by
    rw [card_erase_of_mem hz, size]
    omega
  have retained : ∃ x ∈ A.erase z, col x z = r := by
    obtain ⟨x, hx, y, hy, xy, e⟩ := edge
    by_cases xz : x = z
    · subst x
      exact ⟨y, mem_erase.mpr ⟨xy.symm, hy⟩, (sym y z).trans e⟩
    by_cases yz : y = z
    · subst y
      exact ⟨x, mem_erase.mpr ⟨xz, hx⟩, e⟩
    exact False.elim (clean ⟨x, mem_erase.mpr ⟨xz, hx⟩, y, mem_erase.mpr ⟨yz, hy⟩, xy, e⟩)
  obtain ⟨x, hx, e⟩ := retained
  have seen : c ∈ incident col (A.erase z) x := by
    rw [full_incident sym (sp.restrict sub) pal' nt eq hx]
    exact hc
  obtain ⟨y, hy, f⟩ := mem_image.mp seen
  exact fork sym g (sub hx) hz (sub (mem_erase.mp hy).2) (mem_erase.mp hx).1
    (mem_erase.mp hy).1.symm e f (mem_erase.mp hc).1.symm

/-- If both equalities hold on a cut, at least two triangle colours are needed. -/
theorem Cut.two_colours_needed (cut : Cut col U A Z r) (sym : Symm col)
    (g : Gallai col U) (sp : Splits col U) (adm : Admissible col U)
    (pal : Palette col U K) (hk : 2 ≤ K.card) (allow : Allowed col U S)
    (ea : Edge col A r) (ez : Edge col Z r)
    (ca : OneCover col A r) (cz : OneCover col Z r)
    (sa : A.card = B (K.erase r).card + 1) (sz : Z.card = B (K.erase r).card + 1) :
    2 ≤ S.card := by
  by_contra small
  have rs := allow r (cut.triangle ea)
  have only : ∀ d, Triangle col U d → d = r :=
    fun d h => card_le_one.mp (show S.card ≤ 1 by omega) d (allow d h) r rs
  have pos : 0 < (K.erase r).card := by
    rw [card_erase_of_mem (cut.used pal)]
    omega
  obtain ⟨c, hc⟩ := card_pos.mp pos
  exact cut.incompatible sym adm
    (saturated_side sym (g.restrict cut.left) (sp.restrict cut.left) (pal.restrict cut.left)
      (fun d t => only d (t.extend cut.left)) ea ca sa hc)
    (saturated_side sym (g.restrict cut.right) (sp.restrict cut.right) (pal.restrict cut.right)
      (fun d t => only d (t.extend cut.right)) ez cz sz hc)

/-- In three colours, a side with six vertices and an internal joining-colour
edge supplies a triangle in the joining colour and any chosen second colour. -/
theorem Cut.six_side (cut : Cut col U A Z r) (sym : Symm col) (g : Gallai col U)
    (adm : Admissible col U) (pal : Palette col U K) (three : K.card = 3)
    (ea : Edge col A r) (ez : Edge col Z r) (six : 6 ≤ A.card) (hc : c ∈ K.erase r) :
    PairThree col A r c := by
  by_contra none
  obtain ⟨x, hx, y, hy, xy, exy⟩ := ea
  obtain ⟨a, ha, b, hb, ab, eab⟩ := ez
  have rc := (mem_erase.mp hc).1.symm
  have hr : r ∈ K.erase c := mem_erase.mpr ⟨rc, cut.used pal⟩
  have small : (K.erase c).card ≤ 2 := by
    rw [card_erase_of_mem (mem_erase.mp hc).2, three]
  have inside := pal.restrict cut.left
  let D := (A.erase x).erase y
  have sub : D ⊆ A := Subset.trans (erase_subset _ _) (erase_subset _ _)
  have nD : 3 ≤ D.card := by
    have my : y ∈ A.erase x := mem_erase.mpr ⟨xy.symm, hy⟩
    dsimp [D]
    rw [card_erase_of_mem my, card_erase_of_mem hx]
    omega
  have linkx : ∀ u ∈ D, col x u ∈ K.erase c := by
    intro u hu
    have xu := (mem_erase.mp (mem_erase.mp hu).2).1.symm
    exact mem_erase.mpr ⟨fun f => none (fork sym (g.restrict cut.left)
      hx hy (sub hu) xy xu exy f rc), inside x hx u (sub hu) xu⟩
  have linky : ∀ u ∈ D, col y u ∈ K.erase c := by
    intro u hu
    have yu := (mem_erase.mp hu).1.symm
    exact mem_erase.mpr ⟨fun f => none (fork sym (g.restrict cut.left)
      hy hx (sub hu) xy.symm yu ((sym y x).trans exy) f rc), inside y hy u (sub hu) yu⟩
  have mono : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → col u v = c := by
    intro u hu v hv uv
    by_contra diff
    have pair : ({u,v} : Finset V) ⊆ D := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have edge : col u v ∈ K.erase c :=
      mem_erase.mpr ⟨diff, inside u (sub hu) v (sub hv) uv⟩
    have pp := (palette_pair sym edge).add_vertex (a := y) sym (fun w hw => linky w (pair hw))
    have pp' : Palette col {x,y,u,v} (K.erase c) := by
      apply pp.add_vertex sym
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · rw [exy]; exact hr
      · exact linkx w (pair hw)
    have pa : ({x,y,u,v} : Finset V) ⊆ A := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact hx
      rcases mem_insert.mp hw with rfl | hw
      · exact hy
      exact sub (pair hw)
    have pz : ({a,b} : Finset V) ⊆ Z := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have size := cut.sum_le sym adm pa pz hr small pp'
      (palette_pair sym (show col a b ∈ K.erase c by rwa [eab]))
    have xx : x ∉ ({y,u,v} : Finset V) := by
      intro m
      rcases mem_insert.mp m with he | m
      · exact xy he
      exact (mem_erase.mp (mem_erase.mp (pair m)).2).1 rfl
    have yy : y ∉ ({u,v} : Finset V) := fun m => (mem_erase.mp (pair m)).1 rfl
    rw [card_insert_of_notMem xx, card_insert_of_notMem yy, card_pair uv, card_pair ab] at size
    omega
  obtain ⟨T, ht, nt⟩ := exists_subset_card_eq nD
  apply none
  exact ⟨T, Subset.trans ht sub, nt, fun u hu v hv uv =>
    mem_insert.mpr (Or.inr (mem_singleton.mpr (mono u (ht hu) v (ht hv) uv)))⟩

theorem Cut.no_twelve (cut : Cut col U A Z r) (sym : Symm col) (g : Gallai col U)
    (adm : Admissible col U) (pal : Palette col U K) (three : K.card = 3)
    (ea : Edge col A r) (ez : Edge col Z r) (sa : 6 ≤ A.card) (sz : 6 ≤ Z.card) : False := by
  have pos : 0 < (K.erase r).card := by
    rw [card_erase_of_mem (cut.used pal), three]
    decide
  obtain ⟨c, hc⟩ := card_pos.mp pos
  exact cut.incompatible sym adm (cut.six_side sym g adm pal three ea ez sa hc)
    ((cut.reverse sym).six_side sym g adm pal three ez ea sz hc)

end SixGallai

#print axioms SixGallai.Edge
#print axioms SixGallai.OneCover
#print axioms SixGallai.Cut.left
#print axioms SixGallai.Cut.right
#print axioms SixGallai.Cut.reverse
#print axioms SixGallai.Cut.order
#print axioms SixGallai.Cut.used
#print axioms SixGallai.Cut.triangle
#print axioms SixGallai.Cut.sum_le
#print axioms SixGallai.Palette.add_vertex
#print axioms SixGallai.palette_pair
#print axioms SixGallai.PairThree
#print axioms SixGallai.Cut.incompatible
#print axioms SixGallai.fork
#print axioms SixGallai.saturated_side
#print axioms SixGallai.Cut.two_colours_needed
#print axioms SixGallai.Cut.six_side
#print axioms SixGallai.Cut.no_twelve
