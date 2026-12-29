import WalkPorts

/-! Nonbacktracking cycles in the simple kernel carry a quantitative penalty. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G F : Graph α} {p : α → α → α}
variable {a b u v w : α} {h m : ℕ} {M : ℝ}

/-- A route on oriented edges, counting transitions. A return to the initial
edge in a positive number h of transitions is a cyclic nonbacktracking walk. -/
inductive Route (F : Graph α) (a b : α) : ℕ → α → α → Prop where
  | first (hab : b ∈ F.N a) : Route F a b 0 a b
  | step {h : ℕ} {u v w : α} (e : Route F a b h u v) (hw : w ∈ F.N v)
      (hne : u ≠ w) : Route F a b (h+1) v w

omit [DecidableEq α] in
lemma Route.last (e : F.Route a b h u v) : v ∈ F.N u := by
  cases e with
  | first he => exact he
  | step _ he _ => exact he

lemma ThreeSubdivision.branch_degree (σ : G.ThreeSubdivision F p) (hv : v ∈ F.V) :
    G.D v = F.D v := by
  rw [D,σ.branch_neighbors v hv,card_image_of_injOn]
  · rfl
  · intro x hx z hz he
    exact (σ.injective v x v z hx hz he).2

lemma ThreeSubdivision.separate (σ : G.ThreeSubdivision F p) (hu : u ∈ F.N v)
    (hw : w ∈ F.V) : p v u ≠ w := by
  intro he
  exact σ.interior v u hu (he.symm ▸ hw)

lemma Route.lift (e : F.Route a b h u v) (σ : G.ThreeSubdivision F p)
    (hd : ∀ z ∈ F.V, F.D z = 7) :
    G.Passage (p a b) h (p u v) (p v u) ∧
      (h ≠ 0 → G.Passage (p a b) h u (p u v)) := by
  have cross (i j : α) (hj : j ∈ F.N i) : p j i ∈ G.N (p i j) := by
    simp [σ.neighbors i j hj]
  induction e with
  | first hab => exact ⟨.start (cross a b hab),fun h => (h rfl).elim⟩
  | @step h u v w e hw hne ih =>
    have hv := e.last
    have hvV := F.sub u hv
    have e1 := ih.1.inner (G.flip (σ.incident v u (F.flip hv)))
      (σ.separate hv hvV) (σ.degree v u (F.flip hv))
    have hne' : p v u ≠ p v w := fun he =>
      hne (σ.injective v u v w (F.flip hv) hw he).2
    have h7 : G.D v = 7 := (σ.branch_degree hvV).trans (hd v hvV)
    have e2 := e1.branch (σ.incident v w hw) hne' (by omega)
    exact ⟨e2.inner (cross v w hw) (σ.separate (F.flip hw) hvV).symm
      (σ.degree v w hw),fun _ => e2⟩

/-- Explicit penalty for *every* cyclic nonbacktracking walk in a recovered
kernel. The additive loss grows logarithmically in the number of edges. -/
theorem Route.cycle_penalty (e : F.Route a b h a b) (hh : h ≠ 0)
    (σ : G.ThreeSubdivision F p) (hd : ∀ z ∈ F.V, F.D z = 7)
    (r : G.RegularRuns) (hc : G.Connected) (hm : G.mass G.V = 2*m)
    (hp : G.Peak M) (hb : M ≤ 2*(m:ℝ)+1) :
    5/13 * (M/(6:ℝ)^h - 58) ≤ 105/104*(M+loss m) - (2*(m:ℝ)-2) :=
  ((e.lift σ hd).2 hh).penalty r (σ.degree a b e.last) hc hm hp hb

theorem boundary_cycles (hc : G.Connected) (hm : G.mass G.V = 2*m)
    (hl : 12000000 ≤ m) (ht : 21*G.V.card = 16*m) (hp : G.Peak M)
    (hb : M < 2*(m:ℝ)+1) :
    ∃ (F : Graph α) (p : α → α → α), F.Connected ∧ (∀ v ∈ F.V, F.D v = 7) ∧
      G.V.card = 8*F.V.card ∧ 21*F.V.card = 2*m ∧ ThreeSubdivision G F p ∧
      ∀ a b h, h ≠ 0 → F.Route a b h a b →
        5/13 * (M/(6:ℝ)^h - 58) ≤ 105/104*(M+loss m) - (2*(m:ℝ)-2) := by
  obtain ⟨F,p,hf,hd,hn,he,σ⟩ := boundary_simple hc hm hl ht hp hb
  have r := boundary_signature hc hm hl ht
    (fun _ hx _ hy => (hp.1 _ hx _ hy).trans_lt hb)
  exact ⟨F,p,hf,hd,hn,he,σ,fun _ _ _ hh e => e.cycle_penalty hh σ hd r hc hm hp hb.le⟩

end WalkExtrema.Graph
