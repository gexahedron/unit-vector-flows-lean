module

public import JainFirst.Floer.ContinuationStationaryChord
public import Mathlib.Data.Matrix.Basic

/-!
# Continuation columns from the actual energy inequality

If every index-zero continuation solution leaving a selected chord has
nonpositive energy, positivity and zero-energy rigidity identify the entire
column with the stationary solution. Its existence and uniqueness are proved
for the native continuation equation. The remaining index and coefficient
normalizations are stated explicitly.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : StripData form} {D : ContinuationData form}
  {L₀ L₁ : Set M} {ι K : Type} [AddCommMonoid K]
  (x : ι → HamiltonianChord D₀ L₀ L₁)

abbrev NativeContinuationTrajectory (i j : ι) :=
  ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) (x i).val (x j).val

/-- The native, parametrized index-zero continuation solutions. There is no
translation quotient for domain-dependent continuation data. -/
def indexZeroContinuation
    (index : ∀ i j, NativeContinuationTrajectory (D := D) x i j → ℤ) (i j : ι) :=
  {u : NativeContinuationTrajectory (D := D) x i j // index i j u = 0}

/-- Nonpositive energy makes each selected native fibre a subsingleton.
Finiteness follows from uniqueness and requires no compactness theorem. -/
theorem indexZeroContinuation_subsingleton [T2Space M]
    (index : ∀ i j, NativeContinuationTrajectory (D := D) x i j → ℤ) (i j : ι)
    (henergy : ∀ u : NativeContinuationTrajectory (D := D) x i j,
      index i j u = 0 → u.energy ≤ 0) :
    Subsingleton (indexZeroContinuation x index i j) := by
  refine ⟨fun u v ↦ Subtype.ext ?_⟩
  exact u.val.eq_of_energy_eq_zero v.val
    (le_antisymm (henergy u.val u.property) u.val.energy_nonneg)
    (le_antisymm (henergy v.val v.property) v.val.energy_nonneg)

/-- In particular, every nonpositive-energy index-zero continuation fibre
is finite before any moduli-space compactification is constructed. -/
theorem indexZeroContinuation_finite [T2Space M]
    (index : ∀ i j, NativeContinuationTrajectory (D := D) x i j → ℤ) (i j : ι)
    (henergy : ∀ u : NativeContinuationTrajectory (D := D) x i j,
      index i j u = 0 → u.energy ≤ 0) :
    Finite (indexZeroContinuation x index i j) := by
  have := indexZeroContinuation_subsingleton x index i j henergy
  infer_instance

variable (index : ∀ i j, NativeContinuationTrajectory (D := D) x i j → ℤ)
  [∀ i j, Fintype (indexZeroContinuation x index i j)]
  (weight : ∀ {i j}, NativeContinuationTrajectory (D := D) x i j → K)

/-- The finite weighted count of actual index-zero continuation solutions,
with input columns and output rows. -/
def nativeContinuationCount : Matrix ι ι K := fun j i ↦
  ∑ u : indexZeroContinuation x index i j, weight u.val

variable [T2Space M] [One K] [DecidableEq ι]

/-- An actual nonpositive-energy column is the stationary unit column.
Finiteness, the index-zero energy bound, stationary index normalization and
stationary weight normalization remain geometric inputs. -/
theorem nativeContinuationCount_column
    (hH : ∀ z p, D.hamiltonian (z, p) = D₀.hamiltonian (z.2, p))
    (hx : Injective x) (i : ι)
    (henergy : ∀ j (u : NativeContinuationTrajectory (D := D) x i j), index i j u = 0 → u.energy ≤ 0)
    (hindex : index i i (stationaryContinuationStrip D₀ D hH (x i)) = 0)
    (hweight : weight (stationaryContinuationStrip D₀ D hH (x i)) = 1) :
    ∀ j, nativeContinuationCount x index weight j i = if j = i then 1 else 0 := by
  classical
  intro j
  by_cases hji : j = i
  · subst j
    let u₀ : indexZeroContinuation x index i i :=
      ⟨stationaryContinuationStrip D₀ D hH (x i), hindex⟩
    have huniq : ∀ u : indexZeroContinuation x index i i, u = u₀ := by
      intro u
      apply Subtype.ext
      exact stationaryContinuationStrip_unique D₀ D hH (x i) u.val
        (le_antisymm (henergy i u.val u.property) u.val.energy_nonneg)
    let : Unique (indexZeroContinuation x index i i) := ⟨⟨u₀⟩, huniq⟩
    simp only [nativeContinuationCount, Fintype.sum_unique, ↓reduceIte]
    exact (congrArg (fun u : indexZeroContinuation x index i i ↦ weight u.val)
      (huniq default)).trans hweight
  · have : IsEmpty (indexZeroContinuation x index i j) := ⟨fun u ↦ by
      have he : u.val.energy = 0 :=
        le_antisymm (henergy j u.val u.property) u.val.energy_nonneg
      have hend := u.val.input_eq_output_of_energy_eq_zero he
      exact hji (hx (Subtype.ext hend)).symm⟩
    simp only [nativeContinuationCount, Finset.univ_eq_empty, Finset.sum_empty,
      hji, ↓reduceIte]

end JainFirst.Pairwise
