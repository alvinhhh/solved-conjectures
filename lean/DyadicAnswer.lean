import DyadicExchange
import DyadicUpper
import DyadicPair

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace DyadicMeans

theorem total_mass {k : ℕ} {p : ℕ → ℝ} (h : Permuted k p) : HasSum p 1 := by
  obtain ⟨σ, hzero, _, hp⟩ := h
  have h0 : HasSum w 2 := hasSum_geometric_two
  have hs : Summable (fun i => w (σ i)) := h0.summable.comp_injective σ.injective
  have he := hs.sum_add_tsum_nat_add 1
  have hall : (∑' i, w (σ i)) = 2 := (σ.tsum_eq w).trans h0.tsum_eq
  have ht : (fun i => w (σ (i+1))) = p := funext fun i => (hp i).symm
  have hz : w 0 = 1 := pow_zero _
  rw [Finset.sum_range_one, hzero, hall, ht, hz] at he
  have hp' : Summable p := by
    rw [← ht]
    exact (summable_nat_add_iff (f := fun i => w (σ i)) 1).2 hs
  exact hp'.hasSum_iff.mpr (by linarith)

theorem permutation_prefix {k m : ℕ} {p : ℕ → ℝ} (hk : 2 ≤ k) (hm : k ≤ m)
    (h : Permuted k p) (a : Code m) (ha : StrictMono a) (hb : Best p a) :
    ∀ j : Fin (m+1), j.val+2 < m → a j = x j.val := by
  obtain ⟨ht, hp⟩ := permuted_facts h
  obtain ⟨b, hbd⟩ := upper ht hp hk hm
  exact prefix_of_bound ht hp hb ha ((hb b).trans hbd)
    (fun _i hi z => pair_bound h hm hi z)

def distortion {n : ℕ} (hn : 0 < n) (p : ℕ → ℝ) (a : Fin n → ℝ) : ℝ :=
  ∑' i : ℕ, p i * (Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun j => ((i : ℝ) + 1 - a j)^2))

/-- In one-based notation the first n−3 means are 1 through n−3.
This uses n≥k+1, including all n≥k+2 asked for in Conjecture 1.5. -/
theorem initial_means {k n : ℕ} {p : ℕ → ℝ} (hk : 2 ≤ k) (hn : k+1 ≤ n)
    (h : Permuted k p) (a : Fin n → ℝ) (ha : StrictMono a)
    (hb : ∀ b : Fin n → ℝ, distortion (by omega) p a ≤ distortion (by omega) p b) :
    ∀ j : Fin n, j.val+3 < n → a j = (j.val:ℝ)+1 := by
  cases n with
  | zero => omega
  | succ m =>
    intro j hj
    exact permutation_prefix hk (show k ≤ m by omega) h a ha hb j (by omega)

#print axioms total_mass
#print axioms permutation_prefix
#print axioms initial_means
end DyadicMeans
