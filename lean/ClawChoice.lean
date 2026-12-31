import ClawGraph
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section
namespace ClawStars
open Finset
open scoped Classical

variable {V : Type*} {G : Graph V} {K : Family V} {w : V → ℕ}
variable {A F X Y : Finset V} {v : V}

theorem Graph.Independent.shrink (a : G.Independent A) (sub : F ⊆ A) :
    G.Independent F := fun i hi j hj ↦ a i (sub hi) j (sub hj)

/-- Prefer larger independent sets. Among sets of the same size the
    largest priority at which they differ decides. -/
def Better (w : V → ℕ) (A F : Finset V) : Prop :=
  #A < #F ∨ (#A = #F ∧ ∃ y ∈ F, y ∉ A ∧ ∀ a ∈ A, a ∉ F → w a < w y)

theorem Better.asymm (p : Better w A F) (q : Better w F A) : False := by
  rcases p with h|⟨h,y,yf,ya,hy⟩ <;> rcases q with k|⟨k,a,aa,af,ha⟩
  · omega
  · omega
  · omega
  exact (hy a aa af).not_ge (ha y yf ya).le

theorem Better.pivot (p : Better w A F) :
    ∃ y ∈ F \ A, #A = #F → ∀ a ∈ A, a ∉ F → w a < w y := by
  rcases p with h|⟨_,y,yf,ya,hy⟩
  · obtain ⟨y,yf,ya⟩ := Finset.not_subset.mp
      (show ¬F ⊆ A from fun a ↦ h.not_ge (card_le_card a))
    exact ⟨y,mem_sdiff.mpr ⟨yf,ya⟩,fun e ↦ (h.ne e).elim⟩
  exact ⟨y,mem_sdiff.mpr ⟨yf,ya⟩,fun _ ↦ hy⟩

/-- In a nonmember there is an independent subset better than every
    specified independent member. -/
def Ordered (G : Graph V) (w : V → ℕ) (K : Family V) : Prop :=
  ∀ A ∈ K, G.Independent A → ∀ X : Finset V, X ∉ K →
    ∃ F ⊆ X, G.Independent F ∧ Better w A F

structure First (G : Graph V) (w : V → ℕ) (K : Family V) (A : Finset V) : Prop where
  mem : A ∈ K
  ind : G.Independent A
  wins : ∀ T ∈ K, G.Independent T → T ≠ A → Better w T A

theorem First.exclude (p : First G w K A) (ind : G.Independent F) (b : Better w A F) :
    F ∉ K := by
  intro fk
  by_cases e : F = A
  · subst F
    exact b.asymm b
  exact b.asymm (p.wins F fk ind e)

theorem Ordered.drop (o : Ordered G w K) (p : First G w K A) :
    Ordered G w (removeStar K A) := by
  intro T hT iT Z hZ
  obtain ⟨tk,na⟩ := mem_removeStar.mp hT
  by_cases az : A ⊆ Z
  · exact ⟨A,az,p.ind,p.wins T tk iT (fun e ↦ na e.ge)⟩
  exact o T tk iT Z (fun zk ↦ hZ (mem_removeStar.mpr ⟨zk,az⟩))

open Colex in
theorem first_exists (inj : Function.Injective w) (closed : DownClosed K)
    (ne : K.Nonempty) (G : Graph V) : ∃ A, First G w K A := by
  let J := K.filter G.Independent
  obtain ⟨Z,hZ⟩ := ne
  have hJ : J.Nonempty := ⟨∅,mem_filter.mpr
    ⟨closed Z hZ ∅ (empty_subset _),fun _ h ↦ (notMem_empty _ h).elim⟩⟩
  obtain ⟨M,m,top⟩ := exists_max_image J Finset.card hJ
  let L := J.filter fun I ↦ #I = #M
  obtain ⟨A,a,win⟩ := exists_max_image L (fun I ↦ toColex (I.image w))
    ⟨M,mem_filter.mpr ⟨m,rfl⟩⟩
  obtain ⟨aJ,aM⟩ := mem_filter.mp a
  obtain ⟨aK,iA⟩ := mem_filter.mp aJ
  refine ⟨A,aK,iA,?_⟩
  intro T tK iT ne
  have tJ : T ∈ J := mem_filter.mpr ⟨tK,iT⟩
  have le : #T ≤ #A := (top T tJ).trans aM.ge
  rcases le.lt_or_eq with h|h
  · exact Or.inl h
  have lt : toColex (T.image w) < toColex (A.image w) :=
    lt_of_le_of_ne (win T (mem_filter.mpr ⟨tJ,h.trans aM⟩)) (fun e ↦
      ne (image_injective inj (toColex.injective e)))
  obtain ⟨n,na,nt,hn⟩ := Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mp lt
  obtain ⟨y,ya,rfl⟩ := mem_image.mp na
  refine Or.inr ⟨h,y,ya,fun t ↦ nt (mem_image_of_mem _ t),?_⟩
  intro x xt xa
  apply hn _ (mem_image_of_mem _ xt)
  intro h'
  obtain ⟨z,za,e⟩ := mem_image.mp h'
  exact xa ((inj e) ▸ za)

theorem ind_lt [Fintype V] {n : ℕ} (h : A ∈ G.complex n) (ind : G.Independent A) :
    #A < n := by
  by_contra! hn
  obtain ⟨T,ta,tc⟩ := exists_subset_card_eq hn
  exact mem_complex.mp h ⟨T,ta,tc,ind.shrink ta⟩

theorem complex_ordered [Fintype V] (G : Graph V) (w : V → ℕ) (n : ℕ) :
    Ordered G w (G.complex n) := by
  intro A hA ind Z hz
  rw [mem_complex] at hz
  obtain ⟨F,fz,fc,fi⟩ := not_not.mp hz
  exact ⟨F,fz,fi,Or.inl ((ind_lt hA ind).trans_eq fc.symm)⟩

end ClawStars
end
