import WalkCoverage
import WalkAllocation

/-! Consecutive directed edges of a run carry the same two endpoint
parameters. The formulas use incidences and allow a run to close at its start. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {q : α → α → ℝ}
variable {x y u : α}

def runLength (G : Graph α) (x y : α) : ℕ := G.depth x y + G.depth y x + 1

def baseArm (G : Graph α) (q : α → α → ℝ) (x y : α) : ℝ :=
  G.arm q x y - G.depth x y

lemma run_reverse (G : Graph α) (x y : α) :
    G.runLength x y = G.runLength y x := by
  unfold runLength
  omega

lemma Calibrated.same_run (c : G.Calibrated q) (hne : y ≠ u) (hp : G.N x = {y,u}) :
    G.runLength x y = G.runLength u x ∧
    G.baseArm q x y = G.baseArm q u x ∧ G.baseArm q y x = G.baseArm q x u := by
  have hp' : G.N x = {u,y} := by rw [hp,pair_comm]
  have h1 := c.short.depth_step hne hp
  have h2 := c.short.depth_step hne.symm hp'
  refine ⟨by unfold runLength; omega, ?_, ?_⟩
  · unfold baseArm
    rw [c.arm_pair hne hp,h1,Nat.cast_add,Nat.cast_one]
    ring
  · unfold baseArm
    rw [c.arm_pair hne.symm hp',h2,Nat.cast_add,Nat.cast_one]
    ring

private lemma Calibrated.shift_left (c : G.Calibrated q) (i n : ℕ) :
    ∀ x y, y ∈ G.N x → G.depth x y = i+n →
     ∃ u v, v ∈ G.N u ∧ G.depth u v = i ∧ G.runLength u v = G.runLength x y ∧
       G.baseArm q u v = G.baseArm q x y ∧ G.baseArm q v u = G.baseArm q y x := by
  induction n with
  | zero =>
    intro x y hy h
    exact ⟨x,y,hy,by omega,rfl,rfl,rfl⟩
  | succ n ih =>
    intro x y hy h
    have hd := c.short.many x (G.mem_of_adj hy)
    have hd' : G.D x = 2 := by
      by_contra hn
      rw [depth_branch (show 3 ≤ G.D x by omega)] at h
      omega
    obtain ⟨w,hw,hp⟩ := other_neighbor hy hd'
    have he := c.short.depth_step hw.symm hp
    obtain ⟨u,v,ha,hb,hc,h₁,h₂⟩ :=
      ih w x (G.flip (show w ∈ G.N x by simp [hp])) (by omega)
    obtain ⟨hl,ha',hb'⟩ := c.same_run hw.symm hp
    exact ⟨u,v,ha,hb,hc.trans hl.symm,h₁.trans ha'.symm,h₂.trans hb'.symm⟩

lemma Calibrated.position (c : G.Calibrated q) (hy : y ∈ G.N x) {i : ℕ}
    (hi : i < G.runLength x y) :
    ∃ u v, v ∈ G.N u ∧ G.depth u v = i ∧ G.runLength u v = G.runLength x y ∧
       G.baseArm q u v = G.baseArm q x y ∧ G.baseArm q v u = G.baseArm q y x := by
  by_cases h : i ≤ G.depth x y
  · exact c.shift_left i (G.depth x y - i) x y hy (by omega)
  unfold runLength at hi
  obtain ⟨u,v,hv,hk,hl,ha,hb⟩ :=
    c.shift_left (G.depth x y + G.depth y x - i) (i - G.depth x y) y x (G.flip hy) (by omega)
  have hl' : G.runLength v u = G.runLength x y := by
    rw [G.run_reverse v u,hl,G.run_reverse y x]
  unfold runLength at hl
  exact ⟨v,u,G.flip hv,by omega,hl',hb,ha⟩

lemma Short.zero_branch (h : G.Short) (hy : y ∈ G.N x) (hz : G.depth x y = 0) :
    3 ≤ G.D x := by
  have hd := h.many x (G.mem_of_adj hy)
  by_contra hn
  obtain ⟨u,hu,hp⟩ := other_neighbor hy (show G.D x = 2 by omega)
  have he := h.depth_step hu.symm hp
  omega

lemma Calibrated.at_branch (c : G.Calibrated q) (hy : y ∈ G.N x) (hd : 3 ≤ G.D x) :
    G.baseArm q x y = G.arm q x y ∧
    q y x = 1 / ((G.runLength x y:ℝ) + G.baseArm q y x) ∧
    level (G.runLength x y) (G.baseArm q x y) (G.baseArm q y x) = G.incoming q x := by
  have h1 : G.baseArm q x y = G.arm q x y := by simp [baseArm,depth_branch hd]
  have h2 : q y x = 1 / ((G.runLength x y:ℝ) + G.baseArm q y x) := by
    rw [c.edge_weight (G.flip hy)]
    unfold runLength baseArm
    rw [depth_branch hd]
    push_cast
    ring
  refine ⟨h1,h2,?_⟩
  rw [level,h1,← h2,arm,← rest_add hy]
  simp

private lemma Calibrated.endpoint (c : G.Calibrated q) (hy : y ∈ G.N x) :
    0 < G.baseArm q x y ∧ G.baseArm q x y ≤ 2 ∧
    (2 ≤ (G.runLength x y:ℝ) + G.baseArm q y x → G.baseArm q x y ≤ 1.5) := by
  obtain ⟨u,v,hv,hz,hl,ha,hb⟩ := c.position hy (show 0 < G.runLength x y by
    unfold runLength; omega)
  have hd := c.short.zero_branch hv hz
  obtain ⟨h1,h2,_⟩ := c.at_branch hv hd
  rw [← ha,← hb,← hl,h1]
  refine ⟨c.arm_pos hv,c.arm_bound hv hd,fun h => c.arm_half hv hd ?_⟩
  rw [h2]
  exact one_div_le_one_div_of_le (by norm_num) h

private lemma Calibrated.internal (c : G.Calibrated q) (hy : y ∈ G.N x)
    (i : ℕ) (hi : i < G.runLength x y) :
    (G.baseArm q x y + i)*(G.baseArm q y x + G.runLength x y - i)
      ≤ 1.0001*(G.baseArm q x y+G.baseArm q y x+G.runLength x y) := by
  obtain ⟨u,v,hv,hz,hl,ha,hb⟩ := c.position hy hi
  rw [← ha,← hb,← hl,← hz]
  unfold baseArm runLength
  push_cast
  linarith only [c.cover_product hv]

private lemma bounded_run {a b : ℝ} {L : ℕ} (hn : 0 < L) (hl : L ≤ 4)
    (ha : 0 < a ∧ a ≤ 2 ∧ (2 ≤ (L:ℝ)+b → a ≤ 1.5))
    (hb : 0 < b ∧ b ≤ 2 ∧ (2 ≤ (L:ℝ)+a → b ≤ 1.5))
    (hi : ∀ i : ℕ, i < L → (a+i)*(b+L-i) ≤ 1.0001*(a+b+L)) :
    PathData L a b := by
  refine ⟨?_,ha.1,hb.1,ha.2.1,hb.2.1,ha.2.2,hb.2.2,?_,?_,?_⟩
  · rcases (show L=1 ∨ L=2 ∨ L=3 ∨ L=4 by omega) with rfl|rfl|rfl|rfl <;> norm_num
  · intro h
    have h' : L = 2 := by exact_mod_cast h
    subst L
    have hu := hi 1 (by decide)
    push_cast at hu
    linarith only [hu,ha.2.1,hb.2.1]
  · intro h
    have h' : L = 3 := by exact_mod_cast h
    subst L
    have hu := hi 1 (by decide)
    have hv := hi 2 (by decide)
    push_cast at hu hv
    constructor <;> linarith only [hu,hv,ha.2.1,hb.2.1]
  · intro h
    have h' : L = 4 := by exact_mod_cast h
    subst L
    have hu := hi 2 (by decide)
    push_cast at hu
    linarith only [hu,ha.2.1,hb.2.1,mul_pos ha.1 hb.1]

lemma Calibrated.path_data (c : G.Calibrated q) (hy : y ∈ G.N x) :
    PathData (G.runLength x y) (G.baseArm q x y) (G.baseArm q y x) := by
  have h := c.endpoint (G.flip hy)
  rw [G.run_reverse y x] at h
  have ht := c.short.depth_total hy
  exact bounded_run (by unfold runLength; omega) (by unfold runLength; omega)
    (c.endpoint hy) h (c.internal hy)

end WalkExtrema.Graph
