import WalkNetwork
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The first-step definition is intrinsic. There is a real-valued solution,
unique on the vertex set, for every connected finite graph and target. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {y : α}

/-- Every vertex can be used as a target. -/
def Connected (G : Graph α) : Prop := ∀ y ∈ G.V, G.Reaches y

/-- The table of mean hitting times in start-target order. -/
def Hits (G : Graph α) (H : α → α → ℝ) : Prop :=
  ∀ y ∈ G.V, G.Solution y (fun x => H x y)

omit [DecidableEq α] in
lemma comparison {f g : α → ℝ} (hy : y ∈ G.V) (hr : G.Reaches y) (hz : f y ≤ g y)
    (he : ∀ x ∈ G.V, x ≠ y → G.drift f x ≤ G.drift g x) :
    ∀ x ∈ G.V, f x ≤ g x := by
  intro x hx
  by_contra hn
  have hgt := lt_of_not_ge hn
  obtain ⟨u,hu,hmax⟩ := G.V.exists_max_image (fun v => f v - g v) ⟨y,hy⟩
  let S := G.V.filter (fun v => f v - g v = f u - g u)
  have hs : y ∉ S := by
    intro h
    have h1 := (mem_filter.mp h).2
    have h2 : f x - g x ≤ f u - g u := hmax x hx
    linarith
  have ne : S.Nonempty := ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨v,hv,w,hw,hout⟩ := hr S (filter_subset _ _) ne hs
  have hvy : v ≠ y := by rintro rfl; exact hs hv
  obtain ⟨hvV,heq⟩ := mem_filter.mp hv
  apply (he v hvV hvy).not_gt
  apply sum_lt_sum
  · intro z hz
    have h1 : f z - g z ≤ f u - g u := hmax z (G.sub v hz)
    linarith
  · have hne : f w - g w ≠ f u - g u :=
      fun h => hout (mem_filter.mpr ⟨G.sub v hw,h⟩)
    have h1 : f w - g w < f u - g u := lt_of_le_of_ne (hmax w (G.sub v hw)) hne
    exact ⟨w,hw,by linarith⟩

omit [DecidableEq α] in
lemma solution_unique {f g : α → ℝ} (hy : y ∈ G.V) (hr : G.Reaches y)
    (ef : G.Solution y f) (eg : G.Solution y g) :
    ∀ x ∈ G.V, f x = g x := by
  intro x hx
  exact le_antisymm
    (comparison hy hr (ef.1.trans eg.1.symm).le
      (fun z hz hzy => (ef.2 z hz hzy).trans (eg.2 z hz hzy).symm |>.le) x hx)
    (comparison hy hr (eg.1.trans ef.1.symm).le
      (fun z hz hzy => (eg.2 z hz hzy).trans (ef.2 z hz hzy).symm |>.le) x hx)

private def liftV (G : Graph α) (f : G.V → ℝ) (z : α) : ℝ :=
  if h : z ∈ G.V then f ⟨z,h⟩ else 0

private def operator (G : Graph α) (y : α) : (G.V → ℝ) →ₗ[ℝ] (G.V → ℝ) where
  toFun f x := if x.val = y then f x else
    ∑ z ∈ G.N x.val, (f x - liftV G f z)
  map_add' f g := by
    funext x
    simp only [Pi.add_apply]
    split
    · rfl
    · rw [← sum_add_distrib]
      apply sum_congr rfl
      intro z hz
      simp only [liftV, dite_eq_left (G.sub _ hz), Pi.add_apply]
      ring
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split
    · rfl
    · rw [mul_sum]
      apply sum_congr rfl
      intro z hz
      simp only [liftV, dite_eq_left (G.sub _ hz), Pi.smul_apply, smul_eq_mul]
      ring

private lemma op_target (f : G.V → ℝ) (hy : y ∈ G.V) :
    operator G y f ⟨y,hy⟩ = liftV G f y := by
  simp [operator, liftV, hy]

private lemma op_other (f : G.V → ℝ) {x : α} (hx : x ∈ G.V) (hxy : x ≠ y) :
    operator G y f ⟨x,hx⟩ = G.drift (liftV G f) x + G.D x := by
  change (if x = y then f ⟨x,hx⟩ else ∑ z ∈ G.N x, (f ⟨x,hx⟩ - liftV G f z)) = _
  rw [ite_eq_right hxy, G.drift_expand, show liftV G f x = f ⟨x,hx⟩ by simp [liftV,hx],
    sum_sub_distrib, sum_const, nsmul_eq_mul, D]
  ring

private lemma injective_op (hy : y ∈ G.V) (hr : G.Reaches y) :
    Function.Injective (operator G y) := by
  have h (f g : G.V → ℝ) (hfg : operator G y f = operator G y g) :
      ∀ v ∈ G.V, liftV G f v ≤ liftV G g v := by
    refine comparison hy hr ?_ ?_
    · rw [← op_target f hy, ← op_target g hy, hfg]
    · intro x hx hxy
      have h1 := congrFun hfg ⟨x,hx⟩
      rw [op_other f hx hxy, op_other g hx hxy] at h1
      linarith
  intro f g hfg
  funext x
  have he := le_antisymm (h f g hfg x.val x.property) (h g f hfg.symm x.val x.property)
  simpa [liftV,x.property] using he

lemma solution_exists (hy : y ∈ G.V) (hr : G.Reaches y) : ∃ f, G.Solution y f := by
  obtain ⟨f,hf⟩ := LinearMap.surjective_of_injective (injective_op hy hr)
    (fun x => if x.val = y then (0:ℝ) else G.D x.val)
  refine ⟨liftV G f, ?_, ?_⟩
  · rw [← op_target f hy,hf]
    simp
  · intro x hx hxy
    have h1 := congrFun hf ⟨x,hx⟩
    rw [op_other f hx hxy] at h1
    simp only [ite_eq_right hxy] at h1
    linarith

theorem exists_hits (hc : G.Connected) : ∃ H, G.Hits H := by
  classical
  have h : ∀ y, ∃ f, y ∈ G.V → G.Solution y f := by
    intro y
    by_cases hy : y ∈ G.V
    · obtain ⟨f,hf⟩ := solution_exists hy (hc y hy)
      exact ⟨f,fun _ => hf⟩
    · exact ⟨fun _ => 0,fun h => (hy h).elim⟩
  exact ⟨fun x y => Classical.choose (h y) x,fun y hy => Classical.choose_spec (h y) hy⟩

end WalkExtrema.Graph

/-! Degree excess in graphs of fixed positive cycle rank. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {x y : α}
variable {m k : ℕ}

/-- A graph with m edges and cycle rank k in the eventual range. -/
structure Sparse (G : Graph α) (m k : ℕ) : Prop where
  pos : 1 ≤ k
  count : G.mass G.V = 2*m
  rank : G.V.card + k = m+1
  large : 8*k ≤ G.V.card + 7
  enough : 5*k+6 ≤ G.V.card

/-- Worst ordered-pair time is at most M. -/
def Within (G : Graph α) (H : α → α → ℝ) (M : ℝ) : Prop :=
  ∀ x ∈ G.V, ∀ y ∈ G.V, H x y ≤ M

/-- The center c is universal. Every other vertex has at most one partner. -/
def MatchedStar (G : Graph α) (c : α) : Prop :=
  c ∈ G.V ∧ ∀ x ∈ G.V, x ≠ c →
    G.N x = {c} ∨ ∃ z, z ≠ c ∧ z ≠ x ∧ G.N x = {c,z} ∧ G.N z = {c,x}

lemma Sparse.deg_pos (hs : G.Sparse m k) (hc : G.Connected) (hx : x ∈ G.V) :
    1 ≤ G.D x := by
  have hn : (G.V.erase x).Nonempty := by
    apply card_pos.mp
    have he := card_erase_add_one hx
    have ho := hs.enough
    omega
  obtain ⟨y,hy⟩ := hn
  obtain ⟨hyx,hyV⟩ := mem_erase.mp hy
  obtain ⟨u,hu,z,hz,_⟩ := hc y hyV {x} (singleton_subset_iff.mpr hx)
    (singleton_nonempty _) (by simpa using hyx)
  rw [mem_singleton] at hu
  subst u
  exact card_pos.mpr ⟨z,hz⟩

lemma Sparse.excess (hs : G.Sparse m k) (hd : ∀ v ∈ G.V, 2 ≤ G.D v)
    {S : Finset α} (hS : S ⊆ G.V) :
    (∑ v ∈ S, G.D v) + 2 ≤ 2*k + 2*S.card := by
  have hc := card_sdiff_add_card_eq_card hS
  have hm := hs.count
  rw [G.mass_all, ← sum_sdiff hS] at hm
  have hq := hs.rank
  have hl : 2*(G.V \ S).card ≤ ∑ v ∈ G.V \ S, G.D v := by
    calc
      _ = ∑ _v ∈ G.V \ S, 2 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun v hv => hd v (mem_sdiff.mp hv).1
  omega

/-- A degree-two vertex with no neighbor of higher degree. -/
lemma Sparse.triple (hs : G.Sparse m k) (hd : ∀ v ∈ G.V, 2 ≤ G.D v) :
    ∃ y ∈ G.V, G.D y = 2 ∧ ∀ z ∈ G.N y, G.D z = 2 := by
  let B := G.V.filter fun v => 3 ≤ G.D v
  have hB : B ⊆ G.V := filter_subset _ _
  have hex := hs.excess hd hB
  have hl : 3*B.card ≤ ∑ v ∈ B, G.D v := by
    calc
      _ = ∑ _v ∈ B, 3 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun _ hv => (mem_filter.mp hv).2
  let C := B ∪ B.biUnion G.N
  have hu : C.card ≤ B.card + ∑ v ∈ B, G.D v :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
  have hlt : C.card < G.V.card := by
    have hlarge := hs.large
    omega
  have hn : ¬G.V ⊆ C := fun h => hlt.not_ge (card_le_card h)
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hn
  have hg : G.D y = 2 := by
    have ht : ¬3 ≤ G.D y := fun h => hy' (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hy,h⟩)))
    have := hd y hy
    omega
  refine ⟨y,hy,hg,?_⟩
  intro z hz
  have hzV := G.sub y hz
  have ht : ¬3 ≤ G.D z := fun h => hy' (mem_union.mpr
    (Or.inr (mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨hzV,h⟩,G.flip hz⟩)))
  have := hd z hzV
  omega

lemma other_neighbor {a : α} (hya : y ∈ G.N a) (hd : G.D a = 2) :
    ∃ u, u ≠ y ∧ G.N a = {y,u} := by
  have hcard : ((G.N a).erase y).card = 1 := by
    have h := card_erase_add_one hya
    unfold D at hd
    omega
  obtain ⟨u,hu⟩ := card_eq_one.mp hcard
  have hmem : u ∈ (G.N a).erase y := by simp [hu]
  exact ⟨u,(mem_erase.mp hmem).1,by rw [← hu]; exact (insert_erase hya).symm⟩

lemma degree_pair {a b : α} (hne : a ≠ b) (he : G.N x = {a,b}) :
    G.D x = 2 := card_eq_two.mpr ⟨a,b,hne,he⟩

lemma drift_pair {a b : α} {f : α → ℝ} (e : G.Solution y f) (hxy : x ≠ y)
    (hne : a ≠ b) (he : G.N x = {a,b}) :
    2*f x = 2 + f a + f b := by
  have hv := G.mem_of_adj (show a ∈ G.N x by simp [he])
  have hh := e.2 x hv hxy
  rw [G.drift_expand, degree_pair hne he, he, sum_pair hne, Nat.cast_ofNat] at hh
  linarith

end WalkExtrema.Graph
