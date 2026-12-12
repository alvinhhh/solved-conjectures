import PowerCut
import Mathlib.Data.Finset.Max

namespace RationalPower.Circuits

open Finset

/-- Remove the initial edge of a longest remaining trace. The cut property
survives, and every other indexed trace still uses only the remaining edges. -/
theorem trace_rank {V E ι : Type*} {S T : E → V} {v : Finset V} {e : Finset E}
    (hc : Cut S T v e) (he : Ends S T v e) (hv : v.Nonempty)
    (I : Finset ι) (p : ι → ℕ) (z : ι → ℕ → E)
    (ht : ∀ i ∈ I, Trace S T e (z i) (p i))
    (hu : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p j ≤ p i → ∀ s, z i 0 ≠ z j s) :
    v.card + I.card ≤ e.card + 1 := by
  classical
  have aux (n : ℕ) : ∀ (J : Finset ι) (D : Finset E), J.card ≤ n → J ⊆ I →
      Cut S T v D → Ends S T v D → (∀ i ∈ J, Trace S T D (z i) (p i)) →
      v.card + J.card ≤ D.card + 1 := by
    induction n with
    | zero =>
      intro J D hn _ hcut hends _
      have := cut_card hcut hends hv
      omega
    | succ n ih =>
      intro J D hn hJI hcut hends htrace
      rcases J.eq_empty_or_nonempty with rfl | hJ
      · simpa only [card_empty, Nat.add_zero] using cut_card hcut hends hv
      obtain ⟨i, hi, hmax⟩ := J.exists_max_image p hJ
      have hit := htrace i hi
      have hjcard := card_erase_add_one hi
      have hdcard := card_erase_add_one (hit.mem 0)
      have hrest : ∀ j ∈ J.erase i, Trace S T (D.erase (z i 0)) (z j) (p j) := by
        intro j hj
        obtain ⟨hne, hj'⟩ := mem_erase.mp hj
        have hjt := htrace j hj'
        refine ⟨hjt.pos, hjt.per, ?_, hjt.next⟩
        intro s
        exact mem_erase.mpr ⟨(hu i (hJI hi) j (hJI hj') (Ne.symm hne)
          (hmax j hj') s).symm, hjt.mem s⟩
      have step := ih (J.erase i) (D.erase (z i 0)) (by omega)
        (fun _ hj => hJI (mem_erase.mp hj).2) (cut_erase hcut hit 0)
        (fun f hf => hends f (mem_erase.mp hf).2) hrest
      omega
  exact aux I.card I e le_rfl (fun _ hi => hi) hc he ht

/-- A single periodic trace permits deletion of one edge before counting vertices. -/
theorem trace_exists {V E : Type*} {S T : E → V} {v : Finset V} {e : Finset E}
    (hc : Cut S T v e) (he : Ends S T v e) (hv : v.Nonempty)
    {z : ℕ → E} {p : ℕ} (ht : Trace S T e z p) : v.card ≤ e.card := by
  classical
  have h := cut_card (cut_erase hc ht 0) (fun f hf => he f (mem_erase.mp hf).2) hv
  rwa [card_erase_add_one (ht.mem 0)] at h

end RationalPower.Circuits
