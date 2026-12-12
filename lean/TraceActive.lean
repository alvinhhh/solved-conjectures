import TraceRank
import TraceRotate
import TraceGraph

/-! Periodic representatives at a fixed Rauzy order. A visible class may
start its activity later, so the existence argument has no period cutoff. -/
namespace RationalPower.Circuits

variable {α ι : Type*} [LinearOrder α]

def Visible (w : ℕ → α) (n j : ℕ) (X : ℕ → α) : Prop :=
  ∀ i, block X i (j+1) ∈ Fac w n (j+1)

def Primitive (X : ℕ → α) (p : ℕ) : Prop :=
  0 < p ∧ (∀ i, X (i+p) = X i) ∧
    ∀ a b : ℕ, a < p → b < p → a ≠ b → block X a p ≠ block X b p

private theorem reads {w X : ℕ → α} {n j p : ℕ} (hp : 0 < p)
    (hx : ∀ i, X (i+p) = X i) (hv : Visible w n j X) :
    Trace (List.take j) List.tail (Fac w n (j+1)) (fun i => block X i (j+1)) p := by
  refine ⟨hp,?_,hv,?_⟩
  · intro i
    apply (block_agree _ _ _ _ _).mpr
    intro t _
    rw [show i + p + t = i + t + p by omega, hx]
  · intro i
    exact (windows X j i).2.trans (windows X j (i+1)).1.symm

theorem visible_size {w X : ℕ → α} {n j p : ℕ}
    (hj : j ≤ n) (hp : 0 < p) (hx : ∀ i, X (i+p) = X i) (hv : Visible w n j X) :
    (Fac w n j).card ≤ (Fac w n (j+1)).card := by
  obtain ⟨hc,he,hv'⟩ := graph w n j hj
  exact trace_exists hc he hv' (reads hp hx hv)

theorem active_rank (w : ℕ → α) (n j : ℕ) (hj : j ≤ n)
    (I : Finset ι) (p : ι → ℕ) (X : ι → ℕ → α)
    (hpr : ∀ i ∈ I, Primitive (X i) (p i))
    (hd : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → ∀ a b, ∃ t, X i (a+t) ≠ X k (b+t))
    (hv : ∀ i ∈ I, Visible w n j (X i)) (ha : ∀ i ∈ I, p i ≤ j) :
    (Fac w n j).card + I.card ≤ (Fac w n (j+1)).card + 1 := by
  classical
  have hm : ∀ i, ∃ s, i ∈ I → First (fun a => X i (s+a)) (p i) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨hp,hx,hb⟩ := hpr i hi
      obtain ⟨s,_,hs⟩ := rotate_first (X i) (p i) hp hx hb
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  obtain ⟨s,hs⟩ := Classical.axiomOfChoice hm
  let Y := fun i a => X i (s i + a)
  have hper : ∀ i ∈ I, ∀ t, Y i (t + p i) = Y i t := by
    intro i hi t
    unfold Y
    rw [← Nat.add_assoc, (hpr i hi).2.1]
  have hview : ∀ i ∈ I, Visible w n j (Y i) := by
    intro i hi a
    have heq : block (Y i) a (j+1) = block (X i) (s i+a) (j+1) := by
      apply (block_agree _ _ _ _ _).mpr
      intro t _
      unfold Y
      rw [Nat.add_assoc]
    rw [heq]
    exact hv i hi _
  obtain ⟨hc,he,hne⟩ := graph w n j hj
  refine trace_rank hc he hne I p (fun i a => block (Y i) a (j+1))
    (fun i hi => reads (hpr i hi).1 (hper i hi) (hview i hi)) ?_
  intro i hi k hk hik hle a
  refine separate (hpr i hi).1 (hpr k hk).1 hle (ha i hi)
    (hper i hi) (hper k hk) (hs i hi) ?_ a
  intro b
  obtain ⟨t,ht⟩ := hd i hi k hk hik (s i) (s k+b)
  exact ⟨t,by simpa only [Y,Nat.add_assoc] using ht⟩

end RationalPower.Circuits
