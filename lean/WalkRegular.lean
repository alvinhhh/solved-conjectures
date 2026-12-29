import WalkThreshold
import WalkBinary

/-! The directed fixed point on the equality signature is explicit. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {x y z : α}

def rq (G : Graph α) (x y : α) : ℝ := 5 / (8 + 5 * (G.depth x y:ℝ))

lemma RegularRuns.branch_in (r : G.RegularRuns) (hd : 3 ≤ G.D x) (hy : y ∈ G.N x) :
    G.depth y x = 2 := by
  have hh := r.lengths x y hy
  rw [runLength,depth_branch hd] at hh
  omega

lemma RegularRuns.branch_rest (r : G.RegularRuns) (hd : 3 ≤ G.D x) (hy : y ∈ G.N x) :
    G.rest G.rq x y = 5/3 := by
  have hx := r.degrees x (G.mem_of_adj hy) hd
  have hc : ((G.N x).erase y).card = 6 := by
    have := card_erase_add_one hy
    unfold D at hx
    omega
  calc
    G.rest G.rq x y = ∑ _w ∈ (G.N x).erase y, (5/18:ℝ) := by
      apply sum_congr rfl
      intro w hw
      rw [rq,r.branch_in hd (mem_erase.mp hw).2]
      norm_num
    _ = _ := by rw [sum_const,nsmul_eq_mul,hc]; norm_num

lemma RegularRuns.internal_depths (r : G.RegularRuns) (hne : y ≠ z)
    (hp : G.N x = {y,z}) :
    (G.depth y x = 0 ∧ G.depth z x = 1) ∨
    (G.depth y x = 1 ∧ G.depth z x = 0) := by
  have hl := r.lengths x y (by simp [hp])
  rw [runLength,r.short.depth_step hne hp] at hl
  omega

lemma RegularRuns.regular_fixed (r : G.RegularRuns) : G.Fixed G.rq := by
  have range (i j : α) (h : j ∈ G.N i) : 1/8 ≤ G.rq i j ∧ G.rq i j ≤ 1 := by
    have hh := r.lengths i j h
    unfold runLength at hh
    rcases (show G.depth i j = 0 ∨ G.depth i j = 1 ∨ G.depth i j = 2 by omega)
      with hd|hd|hd <;> norm_num [rq,hd]
  refine ⟨fun {i j} h => (range i j h).1,fun {i j} h => (range i j h).2,?_⟩
  intro i j hj
  have h := r.short.many i (G.mem_of_adj hj)
  by_cases hd : G.D i = 2
  · obtain ⟨w,hne,hp⟩ := other_neighbor hj hd
    rw [respond,rest_pair hne.symm hp,rq,rq,r.short.depth_step hne.symm hp]
    rcases r.internal_depths hne.symm hp with ⟨_,hw⟩|⟨_,hw⟩ <;> rw [hw] <;> norm_num
  · have h3 : 3 ≤ G.D i := by omega
    rw [respond,r.branch_rest h3 hj,rq,depth_branch h3]
    norm_num

lemma RegularRuns.internal_incoming (r : G.RegularRuns) (hd : G.D x = 2) :
    G.incoming G.rq x = 105/104 ∧ ∀ z ∈ G.N x, 5/13 ≤ G.rq z x := by
  obtain ⟨u,v,hne,hp⟩ := card_eq_two.mp hd
  have hs : G.incoming G.rq x = 105/104 ∧ 5/13 ≤ G.rq u x ∧ 5/13 ≤ G.rq v x := by
    rw [incoming,hp,sum_pair hne,rq,rq]
    rcases r.internal_depths hne hp with ⟨hu,hv⟩|⟨hu,hv⟩ <;> norm_num [hu,hv]
  refine ⟨hs.1,?_⟩
  intro z hz
  rw [hp,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact hs.2.1
  · exact hs.2.2

lemma RegularRuns.internal_exists (r : G.RegularRuns) (hn : G.V.Nonempty) :
    ∃ y ∈ G.V, G.D y = 2 := by
  obtain ⟨x,hx⟩ := hn
  have hl := r.short.many x hx
  by_cases hd : G.D x = 2
  · exact ⟨x,hx,hd⟩
  have h3 : 3 ≤ G.D x := by omega
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < G.D x by omega)
  have h2 := r.branch_in h3 hw
  refine ⟨w,G.sub x hw,?_⟩
  by_contra h
  rw [depth,ite_eq_right h] at h2
  omega

lemma Connected.mean_nonneg (hc : G.Connected) (hx : x ∈ G.V) (hy : y ∈ G.V) :
    0 ≤ G.mean x y := by
  simpa only [trunc_zero] using trunc_le_mean hy (hc y hy) (mean_hits hc y hy) hx 0

def loss (m : ℕ) : ℝ := 7 + 16*(steps m:ℝ)

lemma binary_transfer {m : ℕ} {M : ℝ} (hm : M ≤ 2*(m:ℝ)+1) :
    (1+7*((7:ℝ)/8)^steps m)*M+16*(steps m:ℝ) ≤ M+loss m := by
  have h := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 7*((7:ℝ)/8)^steps m)
  unfold loss
  linarith only [h,binary_error m]

theorem boundary_lower {m : ℕ} {M : ℝ} (hc : G.Connected) (hm : G.mass G.V = 2*m)
    (hl : 12000000 ≤ m) (ht : 21*G.V.card = 16*m) (hp : G.Peak M) :
    104/105*(2*(m:ℝ)-2) - loss m ≤ M := by
  by_cases hb : M < 2*(m:ℝ)+1
  · have r := boundary_signature hc hm hl ht
      (fun _ hx _ hy => (hp.1 _ hx _ hy).trans_lt hb)
    obtain ⟨y,hy,hd⟩ := r.internal_exists (card_pos.mp (by omega))
    have h := r.regular_fixed.target_transfer r.short hy (mean_hits hc y hy)
      (fun x hx => hp.1 x hx y hy) (steps m)
    rw [hm,hd,Nat.cast_mul,Nat.cast_ofNat,(r.internal_incoming hd).1] at h
    linarith only [h,binary_transfer hb.le]
  · unfold loss
    linarith only [hb,Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) (steps m)]

end WalkExtrema.Graph
