import WalkCertificate

/-! A finite bound for all minimizers from one certified comparison graph. -/
noncomputable section
namespace WalkExtrema.Graph
variable {α : Type*} [DecidableEq α] {F : Graph α} {k n m j : ℕ} {ε M : ℝ}

omit [DecidableEq α] in
lemma cycle_scale (hl : 12000000 ≤ m) (hm : 21*n = 2*m) (he : 0 ≤ ε)
    (hL : 104/105*(2*(m:ℝ)-2) - loss m ≤ M)
    (hU : M ≤ 104*(n:ℝ)/5 + 117*ε*(n:ℝ)/8)
    (hj : 5/13 * (M/(6:ℝ)^j - 58) ≤ 105/104*(M+loss m) - (2*(m:ℝ)-2)) :
    (n:ℝ)/6^j ≤ 4 + 2*ε*(n:ℝ) + loss m/7 := by
  have hcount : 21*(n:ℝ) = 2*(m:ℝ) := by exact_mod_cast hm
  have hcost : loss m + 58 ≤ (m:ℝ)/2000 := binary_cost hl
  have h20 : 20*(n:ℝ) ≤ M := by
    linarith only [hL,hcount,hcost,Nat.cast_nonneg (α := ℝ) n]
  have h20' := div_le_div_of_nonneg_right h20 (show (0:ℝ) ≤ 6^j by positivity)
  rw [mul_div_assoc] at h20'
  have hlo : 0 ≤ loss m := by unfold loss; positivity
  linarith only [hj,hU,hcount,h20',hlo,mul_nonneg he (Nat.cast_nonneg (α := ℝ) n)]

/-- Every graph meeting the certified upper bound is a subdivision, and
every cyclic nonbacktracking walk in its kernel obeys the stated bound. -/
theorem certified_structure {G : Graph α} (hc : G.Connected)
    (hv : G.V.card = 8*n) (hm : 21*n = 2*m) (he : G.mass G.V = 2*m)
    (hl : 12000000 ≤ m) (hp : G.Peak M) (hε : 0 ≤ ε) (hs : ε ≤ 1/74)
    (hu : M ≤ 104*(n:ℝ)/5 + 117*ε*(n:ℝ)/8) :
    ∃ (K : Graph α) (p : α → α → α), K.Connected ∧ K.Seven ∧ K.V.card = n ∧
      G.ThreeSubdivision K p ∧ ∀ a b j, j ≠ 0 → K.Route a b j a b →
        (n:ℝ)/6^j ≤ 4 + 2*ε*(n:ℝ) + loss m/7 := by
  have ht : 21*G.V.card = 16*m := by omega
  have hL := boundary_lower hc he hl ht hp
  obtain ⟨K,p,hk,h7,hn,_,σ,hr⟩ := boundary_cycles hc he hl ht hp (Mix7.strict hs hm hu)
  exact ⟨K,p,hk,h7,by omega,σ,fun a b j hj hroute =>
    cycle_scale hl hm hε hL hu (hr a b j hj hroute)⟩

theorem certified_minimum [Encodable α] (e : F.Mix7 k ε) (h : F.Seven)
    (hc : F.Connected) (hn : F.V.card = n) (hm : 21*n = 2*m)
    (hl : 12000000 ≤ m) (hs : ε ≤ 1/74) :
    ∃ M, IsLeast (Values (8*n) m) M ∧
      104/105*(2*(m:ℝ)-2) - loss m ≤ M ∧
      M ≤ 104*(n:ℝ)/5 + 117*ε*(n:ℝ)/8 ∧
      ∀ G : Graph ℕ, G.Connected → G.V.card = 8*n → G.mass G.V = 2*m → G.Peak M →
        ∃ (K : Graph ℕ) (p : ℕ → ℕ → ℕ), K.Connected ∧ K.Seven ∧ K.V.card = n ∧
          G.ThreeSubdivision K p ∧ ∀ a b j, j ≠ 0 → K.Route a b j a b →
            (n:ℝ)/6^j ≤ 4 + 2*ε*(n:ℝ) + loss m/7 := by
  obtain ⟨M,hM,hU⟩ := e.minimum h hc hn (by omega) hm
  obtain ⟨H,hH,hv,he,hp⟩ := hM.1
  refine ⟨M,hM,boundary_lower hH he hl (by omega) hp,hU,?_⟩
  intro G hg hg' hg'' hpeak
  exact certified_structure hg hg' hm hg'' hl hpeak e.nonneg hs hU

end WalkExtrema.Graph
