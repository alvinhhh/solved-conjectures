import AverageDenseArgument
import TransportPrimes
import AveragePlane

noncomputable section
namespace Transport.Average

theorem dense (ε : ℝ) (hε : 0 < ε) :
    ∃ T M : ℕ, 0 < T ∧ ∀ m n : ℕ, M ≤ m → m ≤ n →
      T * n ≤ m * (m - 1) → (1 - ε) * U m n ≤ (D m n : ℝ) :=
  dense_from_estimates TransportPrimes.eventually_exists_prime
    (fun hm hmn hq hb hd => dense_plane_lower hm hmn hq hb hd) ε hε

end Transport.Average
