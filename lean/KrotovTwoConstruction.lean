import KrotovTwoAnswer

noncomputable section
open Classical Module

namespace KrotovTwo

universe u

/-- A finite family of actual projective representatives. -/
structure RepresentativeFamily (F : Type u) [Field F] (m : ℕ)
    (T : Set ((Fin m → F) × (Fin m → F))) where
  Labels : Type u
  finiteLabels : Fintype Labels
  columns : Labels → (Fin m → F) × (Fin m → F)
  representatives : Representatives F T columns

attribute [instance] RepresentativeFamily.finiteLabels

def family_U (F : Type u) [Field F] [Fintype F] (m : ℕ) :
    RepresentativeFamily F m (tileU F m) := by
  have h := representatives_exist (tileU F m) smul_mem_tileU
  let J := Classical.choose h
  have hJ : Nonempty (Fintype J) ∧ ∃ M : J → (Fin m → F) × (Fin m → F),
      Representatives F (tileU F m) M := Classical.choose_spec h
  exact ⟨J, Classical.choice hJ.1, Classical.choose hJ.2, Classical.choose_spec hJ.2⟩

def family_V (F : Type u) [Field F] [Fintype F] (m : ℕ) :
    RepresentativeFamily F m (tileV F m) := by
  have h := representatives_exist (tileV F m) smul_mem_tileV
  let J := Classical.choose h
  have hJ : Nonempty (Fintype J) ∧ ∃ M : J → (Fin m → F) × (Fin m → F),
      Representatives F (tileV F m) M := Classical.choose_spec h
  exact ⟨J, Classical.choice hJ.1, Classical.choose hJ.2, Classical.choose_spec hJ.2⟩

variable {F : Type u} [Field F] [Fintype F] {m : ℕ}

/-- The complete first orientation, for every representative family. -/
theorem theorem2_U (R : RepresentativeFamily F m (tileU F m))
    (hq : 4 ≤ Fintype.card F) (hm : 5 ≤ m)
    (σ : Equiv.Perm R.Labels) (π : R.Labels → Equiv.Perm F) :
    Fintype.card R.Labels = (Fintype.card F ^ m - 1) / (Fintype.card F - 1) ∧
    affineSpan F (relabel σ π '' code R.columns (tileV F m)) = ⊤ ∧
    finrank F (affineSpan F (relabel σ π '' code R.columns (tileV F m))).direction =
      Fintype.card R.Labels :=
  ⟨R.representatives.length_U hm, full_rank_U hq hm R.representatives.covers σ π,
    rank_U hq hm R.representatives.covers σ π⟩

/-- The complete second orientation, for every representative family. -/
theorem theorem2_V (R : RepresentativeFamily F m (tileV F m))
    (hq : 4 ≤ Fintype.card F) (hm : 5 ≤ m)
    (σ : Equiv.Perm R.Labels) (π : R.Labels → Equiv.Perm F) :
    Fintype.card R.Labels = (Fintype.card F ^ m - 1) / (Fintype.card F - 1) ∧
    affineSpan F (relabel σ π '' code R.columns (tileU F m)) = ⊤ ∧
    finrank F (affineSpan F (relabel σ π '' code R.columns (tileU F m))).direction =
      Fintype.card R.Labels :=
  ⟨R.representatives.length_V, full_rank_V hq hm R.representatives.covers σ π,
    rank_V hq hm R.representatives.covers σ π⟩

/-- No supplied matrix or tile hypothesis is needed for the chosen construction. -/
theorem constructed_U (hq : 4 ≤ Fintype.card F) (hm : 5 ≤ m)
    (σ : Equiv.Perm (family_U F m).Labels)
    (π : (family_U F m).Labels → Equiv.Perm F) :
    Fintype.card (family_U F m).Labels =
      (Fintype.card F ^ m - 1) / (Fintype.card F - 1) ∧
    affineSpan F (relabel σ π '' code (family_U F m).columns (tileV F m)) = ⊤ ∧
    finrank F (affineSpan F
      (relabel σ π '' code (family_U F m).columns (tileV F m))).direction =
        Fintype.card (family_U F m).Labels :=
  theorem2_U (family_U F m) hq hm σ π

/-- The reversed construction has the same length and rank conclusion. -/
theorem constructed_V (hq : 4 ≤ Fintype.card F) (hm : 5 ≤ m)
    (σ : Equiv.Perm (family_V F m).Labels)
    (π : (family_V F m).Labels → Equiv.Perm F) :
    Fintype.card (family_V F m).Labels =
      (Fintype.card F ^ m - 1) / (Fintype.card F - 1) ∧
    affineSpan F (relabel σ π '' code (family_V F m).columns (tileU F m)) = ⊤ ∧
    finrank F (affineSpan F
      (relabel σ π '' code (family_V F m).columns (tileU F m))).direction =
        Fintype.card (family_V F m).Labels :=
  theorem2_V (family_V F m) hq hm σ π

variable {G : Type*} [AddCommGroup G]

theorem constructed_U_no_checks (hq : 4 ≤ Fintype.card F) (hm : 5 ≤ m)
    (σ : Equiv.Perm (family_U F m).Labels)
    (π : (family_U F m).Labels → Equiv.Perm F)
    {f : (family_U F m).Labels → F → G} (hf0 : ∀ j, f j 0 = 0)
    (hf : ∀ w ∈ relabel σ π '' code (family_U F m).columns (tileV F m),
      total f w = 0) : ∀ j a, f j a = 0 :=
  no_checks_equiv_U hq hm (family_U F m).representatives.covers σ π hf0 hf

theorem constructed_V_no_checks (hq : 4 ≤ Fintype.card F) (hm : 5 ≤ m)
    (σ : Equiv.Perm (family_V F m).Labels)
    (π : (family_V F m).Labels → Equiv.Perm F)
    {f : (family_V F m).Labels → F → G} (hf0 : ∀ j, f j 0 = 0)
    (hf : ∀ w ∈ relabel σ π '' code (family_V F m).columns (tileU F m),
      total f w = 0) : ∀ j a, f j a = 0 :=
  no_checks_equiv_V hq hm (family_V F m).representatives.covers σ π hf0 hf

end KrotovTwo
