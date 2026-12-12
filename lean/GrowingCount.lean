import GrowingOverlap
import InsertionBound

/-! Doubling charges for distinct indispensable sites fit within the population. -/
noncomputable section
namespace MovingCenters.Incremental
open Finset
open scoped Classical

variable {X : Type*} {D : Dist X} {M : Set X} {B : Balls D M}
  {N C E G P Q T A : Finset X} {U V : Finset (Finset X)} {x z : X} {h b q k e i : ℕ}


variable {L : Layers X} {c : X} {o : Option ℕ}

def load (h e : ℕ) : Option ℕ → ℝ
  | none => 1
  | some i => h / (4 * (2:ℝ)^e * 2^i)

theorem Ticket.size (t : Ticket B N h e L U C c G o) (s : Ready B N h e L U) :
    G ⊆ N ∧ (h : ℝ) ≤ (G.card : ℝ) * load h e o := by
  cases o with
  | none =>
    rw [load,mul_one]
    rcases t with u|u
    · exact ⟨u.1.1,by exact_mod_cast u.1.2.1⟩
    refine ⟨(s.layer _).pack.sub _ u.1.1,?_⟩
    exact_mod_cast (s.epoch.high.le.trans ((s.layer _).pack.size _ u.1.1))
  | some i =>
    change G ∈ L (e+2+i) ∧ Sole B C c G 11 at t
    refine ⟨(s.layer _).pack.sub _ t.1,?_⟩
    have c' : (2:ℝ)^(e+2+i) ≤ G.card := by exact_mod_cast (s.layer _).pack.size _ t.1
    rw [load,← mul_div_assoc,le_div_iff₀ (by positivity)]
    calc
      _ = (2:ℝ)^(e+2+i) * h := by rw [pow_add,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right c' (by positivity)

theorem capacity (s : Ready B N h e L U) {g : X → Finset X} {f : X → Option ℕ}
    (a : ∀ c ∈ C, Ticket B N h e L U C c (g c) (f c)) (x : X) :
    ∑ c ∈ C, (if x ∈ g c then load h e (f c) else 0) ≤ 1 := by
  rw [← sum_filter]
  let A := C.filter (fun c => x ∈ g c)
  have info (c : X) (hc : c ∈ A) := mem_filter.mp hc
  by_cases ex : ∃ c ∈ A, f c = none
  · obtain ⟨c,hc,e0⟩ := ex
    have ac := a c (info c hc).1
    rw [e0] at ac
    have eq : A = {c} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr hc)
      intro z hz
      exact mem_singleton.mpr (ac.first (a z (info z hz).1) s (info c hc).1 (info z hz).1
        ⟨x,(info c hc).2,(info z hz).2⟩).symm
    change ∑ z ∈ A, load h e (f z) ≤ 1
    rw [eq,sum_singleton,e0,load]
  let index := fun c => (f c).getD 0
  have idx (c : X) (hc : c ∈ A) : f c = some (index c) := by
    unfold index
    cases w : f c with
    | none => exact (ex ⟨c,hc,w⟩).elim
    | some j => rfl
  have inj : Set.InjOn index (↑A) := by
    intro c hc z hz eq
    have p := a c (info c hc).1
    have q := a z (info z hz).1
    rw [idx c hc,eq] at p
    rw [idx z hz] at q
    exact p.same q s (info c hc).1 ⟨x,(info c hc).2,(info z hz).2⟩
  have cap : h ≤ 2 * 2^e := by rw [← pow_succ']; exact s.epoch.high.le
  change ∑ c ∈ A, load h e (f c) ≤ 1
  refine le_trans ?_ (InsertionPF.dyadic_agent_load_le_one A index inj
    (by positivity : 0 < (2:ℝ)^e) (Nat.cast_nonneg h) (by exact_mod_cast cap))
  exact le_of_eq (sum_congr rfl (fun c hc => by rw [idx c hc,load]))

theorem Service.essential_count (a : Service B N h e L U C) (s : Ready B N h e L U)
    (essential : ∀ c ∈ C, ¬ Service B N h e L U (C.erase c)) : C.card * h ≤ N.card := by
  have pick : ∀ c : X, ∃ G o, c ∈ C → Ticket B N h e L U C c G o := by
    intro c
    by_cases hc : c ∈ C
    · obtain ⟨G,o,t⟩ := a.private_object (essential c hc)
      exact ⟨G,o,fun _ => t⟩
    exact ⟨∅,none,fun hc' => (hc hc').elim⟩
  choose g f a' using pick
  apply InsertionPF.charge_card_mul_le_population C N h
    (fun c i => if i ∈ g c then load h e (f c) else 0) _ (fun i _ => capacity s a' i)
  intro c hc
  obtain ⟨sub,d⟩ := (a' c hc).size s
  have eq : N.filter (fun i => i ∈ g c) = g c := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp (fun hi => sub hi))
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul]
  exact d

theorem Service.removable (a : Service B N h e L U C) (s : Ready B N h e L U)
    (budget : N.card ≤ k * h) (excess : k < C.card) :
    ∃ c ∈ C, Service B N h e L U (C.erase c) := by
  by_contra! no
  exact (Nat.mul_lt_mul_of_pos_right excess s.epoch.pos).not_ge
    ((a.essential_count s no).trans budget)

end MovingCenters.Incremental

#print axioms MovingCenters.Incremental.load
#print axioms MovingCenters.Incremental.Ticket.size
#print axioms MovingCenters.Incremental.capacity
#print axioms MovingCenters.Incremental.Service.essential_count
#print axioms MovingCenters.Incremental.Service.removable
