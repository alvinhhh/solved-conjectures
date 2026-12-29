import WalkLower
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-! In a graph with a small worst hitting time, consecutive degree-two
vertices have uniformly bounded run lengths. Count backwards from an
oriented edge to get a coordinate on each such run. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α}
variable {m : ℕ} {H : α → α → ℝ} {x y a b u v : α}

structure Short (G : Graph α) : Prop where
  many : ∀ x ∈ G.V, 2 ≤ G.D x
  stop : ∀ {a y b v}, a ≠ b → y ≠ v → G.N y = {a,b} → G.N b = {y,v} →
    G.D a = 2 → 3 ≤ G.D v

omit [DecidableEq α] in
lemma complement_sum {h : α → ℝ} {M : ℝ} (s : G.Solution y h)
    (hx : x ∈ G.V) (hxy : x ≠ y) :
    (∑ z ∈ G.N x, (M - h z)) = (G.D x:ℝ) * (1 + (M - h x)) := by
  have e := s.2 x hx hxy
  rw [G.drift_expand] at e
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  change (G.D x:ℝ) * _ - _ = _
  linarith

lemma short_of_bound (hd : ∀ z ∈ G.V, 2 ≤ G.D z)
    (hm : G.mass G.V = 2*m) (hl : 23 ≤ m) (e : G.Hits H)
    (hw : G.Within H (2*(m:ℝ)+1)) : G.Short := by
  refine ⟨hd, ?_⟩
  intro a y b v hab hyv hy hb hda
  have hay : a ∈ G.N y := by simp [hy]
  have hby : b ∈ G.N y := by simp [hy]
  have hbv : b ∈ G.N v := G.flip (by simp [hb])
  have hyV := G.mem_of_adj hay
  obtain ⟨u,huy,ha⟩ := other_neighbor (G.flip hay) hda
  let h : α → ℝ := fun w => H w y
  let f : α → ℝ := fun w => 2*(m:ℝ)+1-h w
  have he : G.Solution y h := e y hyV
  have hf : ∀ w ∈ G.V, 0 ≤ f w := fun w h' => sub_nonneg.mpr (hw w h' y hyV)
  have ht := G.target_sum hyV he
  rw [degree_pair hab hy,hy,sum_pair hab,hm,Nat.cast_mul,Nat.cast_ofNat] at ht
  have ea := drift_pair he (G.adj_ne hay).symm huy.symm ha
  have eb := drift_pair he (G.adj_ne hby).symm hyv hb
  have hu := hf u (G.sub a (by simp [ha]))
  have hv := hf v (G.mem_of_adj hbv)
  have hv' : f v ≤ 10 := by unfold f at *; linarith [he.1]
  have hb' : (m:ℝ) - 1/2 ≤ f b := by unfold f at *; linarith [he.1]
  have upper : f b ≤ ∑ z ∈ G.N v, f z :=
    single_le_sum (fun z hz => hf z (G.sub v hz)) hbv
  have ev : (∑ z ∈ G.N v, f z) = (G.D v:ℝ)*(1+f v) :=
    complement_sum he (G.mem_of_adj hbv) hyv.symm
  have hdv := hd v (G.mem_of_adj hbv)
  by_contra hn
  rw [show G.D v = 2 by omega,Nat.cast_ofNat] at ev
  have hl' : (23:ℝ) ≤ m := by exact_mod_cast hl
  linarith

/-- At a degree-two initial vertex this gives the previous vertex
on the run, with the forward neighbor excluded. -/
def prev (G : Graph α) (x y : α) : α :=
  if h : y ∈ G.N x ∧ G.D x = 2 then Classical.choose (other_neighbor h.1 h.2) else x

lemma prev_spec (hy : y ∈ G.N x) (hd : G.D x = 2) :
    G.prev x y ≠ y ∧ G.N x = {y,G.prev x y} := by
  unfold prev
  rw [dite_eq_left ⟨hy,hd⟩]
  exact Classical.choose_spec (other_neighbor hy hd)

lemma prev_eq (h : y ≠ u) (hp : G.N x = {y,u}) : G.prev x y = u := by
  obtain ⟨hne,hs⟩ := prev_spec (show y ∈ G.N x by simp [hp]) (degree_pair h hp)
  have hi : G.prev x y ∈ G.N x := by rw [hs]; simp
  simpa [hp,hne] using hi

/-- Number of degree-two vertices immediately preceding this edge,
including the initial vertex, capped at three. -/
def depth (G : Graph α) (x y : α) : ℕ :=
  if G.D x = 2 then
    if G.D (G.prev x y) = 2 then
      if G.D (G.prev (G.prev x y) x) = 2 then 3 else 2
    else 1
  else 0

lemma depth_bound (G : Graph α) (x y : α) : G.depth x y ≤ 3 := by
  unfold depth
  split_ifs <;> omega

lemma depth_branch (h : 3 ≤ G.D x) (y : α) : G.depth x y = 0 := by
  rw [depth, ite_eq_right (by omega)]

lemma Short.depth_step (hs : G.Short) (h : y ≠ u) (hp : G.N x = {y,u}) :
    G.depth x y = G.depth u x + 1 := by
  have hd := degree_pair h hp
  rw [depth, prev_eq h hp, ite_eq_left hd]
  by_cases hu : G.D u = 2
  · obtain ⟨hne,hr⟩ := prev_spec (G.flip (show u ∈ G.N x by simp [hp])) hu
    by_cases h' : G.D (G.prev u x) = 2
    · obtain ⟨hne',ht⟩ := prev_spec (G.flip
        (show G.prev u x ∈ G.N u by rw [hr]; simp)) h'
      have hlast := hs.stop hne.symm hne'.symm hr ht hd
      simp [depth,hu,h',show G.D (G.prev (G.prev u x) u) ≠ 2 by omega]
    · simp [depth,hu,h']
  · simp [depth,hu]

lemma Short.depth_total (hs : G.Short) (hy : y ∈ G.N x) :
    G.depth x y + G.depth y x ≤ 3 := by
  suffices ∀ n : ℕ, ∀ i j : α, j ∈ G.N i → G.depth i j = n →
      G.depth i j + G.depth j i ≤ 3 from this _ x y hy rfl
  intro n
  induction n with
  | zero =>
    intro i j _ h
    rw [h,zero_add]
    exact G.depth_bound j i
  | succ n ih =>
    intro i j hij hn
    have d := hs.many i (G.mem_of_adj hij)
    have h2 : G.D i = 2 := by
      by_contra h3
      rw [depth_branch (show 3 ≤ G.D i by omega)] at hn
      omega
    obtain ⟨w,hw,hp⟩ := other_neighbor hij h2
    have h1 := hs.depth_step hw.symm hp
    have h2' := hs.depth_step hw (show G.N i = {w,j} by rw [hp,pair_comm])
    have bound := ih w i (G.flip (show w ∈ G.N i by simp [hp])) (by omega)
    omega

end WalkExtrema.Graph


/-! A system of nonnegative weights on directed edges. A maximum
subsolution gives a fixed point with quantitative lower bounds. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α}
variable {q p : α → α → ℝ} {x y u : α}

def incoming (G : Graph α) (q : α → α → ℝ) (x : α) : ℝ :=
  ∑ w ∈ G.N x, q w x

def rest (G : Graph α) (q : α → α → ℝ) (x y : α) : ℝ :=
  ∑ w ∈ (G.N x).erase y, q w x

def respond (G : Graph α) (q : α → α → ℝ) (x y : α) : ℝ :=
  G.rest q x y / (1 + G.rest q x y)

def seed (G : Graph α) (x y : α) : ℝ := 1 / (5 + (G.depth x y:ℝ))

structure Fixed (G : Graph α) (q : α → α → ℝ) : Prop where
  low : ∀ {x y}, y ∈ G.N x → 1/8 ≤ q x y
  high : ∀ {x y}, y ∈ G.N x → q x y ≤ 1
  law : ∀ {x y}, y ∈ G.N x → q x y = G.respond q x y

lemma rest_add (hy : y ∈ G.N x) (q : α → α → ℝ) :
    G.rest q x y + q y x = G.incoming q x :=
  sum_erase_add _ _ hy

lemma rest_pair (hne : y ≠ u) (hp : G.N x = {y,u}) (q : α → α → ℝ) :
    G.rest q x y = q u x := by
  simp [rest,hp,hne]

lemma rest_lower (hlo : ∀ {i j}, j ∈ G.N i → 1/8 ≤ q i j) (hy : y ∈ G.N x) :
    ((G.D x:ℝ)-1)/8 ≤ G.rest q x y := by
  have he : ((G.N x).erase y).card + 1 = G.D x := card_erase_add_one hy
  have he' : (((G.N x).erase y).card:ℝ) + 1 = (G.D x:ℝ) := by exact_mod_cast he
  have hl : (∑ _w ∈ (G.N x).erase y, (1/8:ℝ)) ≤ G.rest q x y :=
    sum_le_sum (fun _ hw => hlo (G.flip (mem_erase.mp hw).2))
  rw [sum_const,nsmul_eq_mul] at hl
  linarith

lemma seed_range (G : Graph α) (x y : α) :
    1/8 ≤ G.seed x y ∧ G.seed x y ≤ 1 := by
  have hd : (G.depth x y:ℝ) ≤ 3 := by exact_mod_cast G.depth_bound x y
  have hn : (0:ℝ) ≤ G.depth x y := Nat.cast_nonneg _
  unfold seed
  have h : 0 < 5 + (G.depth x y:ℝ) := by linarith
  exact ⟨(le_div_iff₀ h).mpr (by linarith), (div_le_iff₀ h).mpr (by linarith)⟩

lemma Short.seed_bound (hs : G.Short) (hy : y ∈ G.N x) :
    G.seed x y ≤ G.respond G.seed x y := by
  have h := hs.many x (G.mem_of_adj hy)
  by_cases hd : G.D x = 2
  · obtain ⟨w,hw,hp⟩ := other_neighbor hy hd
    rw [respond, rest_pair hw.symm hp, seed, seed, hs.depth_step hw.symm hp]
    push_cast
    have hn : (0:ℝ) ≤ G.depth w x := Nat.cast_nonneg _
    have he : 0 < 1 + 1 / (5 + (G.depth w x:ℝ)) := by positivity
    apply le_of_eq
    field_simp
    ring
  · have hd' : 3 ≤ G.D x := by omega
    have h3 : (3:ℝ) ≤ G.D x := by exact_mod_cast hd'
    have hr := rest_lower (q := G.seed) (fun {i j} _ => (G.seed_range i j).1) hy
    rw [seed,depth_branch hd',respond]
    push_cast
    refine (le_div_iff₀ (by linarith : 0 < 1 + G.rest G.seed x y)).mpr ?_
    linarith

private def Subfixed (G : Graph α) (q : α → α → ℝ) : Prop :=
  ∀ i j, j ∈ G.N i → G.seed i j ≤ q i j ∧ q i j ≤ 1 ∧ q i j ≤ G.respond q i j

private lemma respond_bounds {x y : α} (hq : ∀ i j, j ∈ G.N i → G.seed i j ≤ q i j)
    (hle : ∀ i j, j ∈ G.N i → q i j ≤ p i j) :
    G.respond q x y ≤ G.respond p x y ∧ G.respond p x y ≤ 1 := by
  have hn : 0 ≤ G.rest q x y := by
    apply sum_nonneg
    intro w hw
    have h := G.flip (mem_erase.mp hw).2
    exact (by norm_num : (0:ℝ) ≤ 1/8).trans ((G.seed_range w x).1.trans (hq w x h))
  have hr : G.rest q x y ≤ G.rest p x y :=
    sum_le_sum (fun w hw => hle w x (G.flip (mem_erase.mp hw).2))
  have a : 0 < 1 + G.rest q x y := by linarith
  have b : 0 < 1 + G.rest p x y := by linarith
  unfold respond
  exact ⟨(div_le_div_iff₀ a b).mpr (by linarith), (div_le_iff₀ b).mpr (by linarith)⟩

theorem Short.fixed_exists (hs : G.Short) : ∃ q, G.Fixed q := by
  let S (i j : α) : Set ℝ := {t | ∃ p, G.Subfixed p ∧ p i j = t}
  let q (i j : α) : ℝ := sSup (S i j)
  have h0 : G.Subfixed G.seed :=
    fun i j h => ⟨le_rfl,(G.seed_range i j).2,hs.seed_bound h⟩
  have hn (i j : α) : (S i j).Nonempty := ⟨_,G.seed,h0,rfl⟩
  have hb (i j : α) (h : j ∈ G.N i) : ∀ a ∈ S i j, a ≤ 1 := by
    rintro _ ⟨p,hp,rfl⟩
    exact (hp i j h).2.1
  have top (p : α → α → ℝ) (hp : G.Subfixed p) (i j : α) (h : j ∈ G.N i) :
      p i j ≤ q i j :=
    le_csSup (show BddAbove (S i j) from ⟨1,fun _ ht => hb i j h _ ht⟩)
      (show p i j ∈ S i j from ⟨p,hp,rfl⟩)
  have hq : G.Subfixed q := by
    intro i j h
    refine ⟨top G.seed h0 i j h, csSup_le (hn i j) (hb i j h), csSup_le (hn i j) ?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact (hp i j h).2.2.trans
      (respond_bounds (x := i) (y := j) (fun u v e => (hp u v e).1) (top p hp)).1
  have ht : G.Subfixed (G.respond q) := by
    intro i j h
    have he := respond_bounds (x := i) (y := j) (fun u v e => (hq u v e).1)
      (fun u v e => (hq u v e).2.2)
    exact ⟨(hq i j h).1.trans (hq i j h).2.2,
      (respond_bounds (x := i) (y := j) (fun u v e => (hq u v e).1)
        (fun _ _ _ => le_rfl)).2, he.1⟩
  exact ⟨q,fun {i j} h => (G.seed_range i j).1.trans (hq i j h).1,
    fun {i j} h => (hq i j h).2.1,fun {i j} h =>
      le_antisymm (hq i j h).2.2 (top _ ht i j h)⟩

end WalkExtrema.Graph
