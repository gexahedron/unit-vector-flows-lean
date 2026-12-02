module

public import JainFirst.Pairwise.NativeContinuationCountColumns
public import JainFirst.Pairwise.VertexContinuationCriterion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The two continuation columns used by the vertex argument

The ordered chords are `(M₊, m₊, M₋, m₋)`. The affine energy-index
formula gives energy zero from a maximum to a maximum, and `δ - π`
from a maximum to a minimum, at index zero. Thus both selected columns
follow from positivity and actual zero-energy rigidity, without a separate
parity comparison. The native energy-index attachment remains explicit.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise

open Floer

/-- The indicator of the two maximum chords. -/
def vertexMaximumIndicator : Fin 4 → ℝ := ![1, 0, 1, 0]

/-- The index-zero energy table, with output rows and input columns. -/
def vertexContinuationEnergy (δ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun j i ↦ (δ - Real.pi) * (vertexMaximumIndicator i - vertexMaximumIndicator j)

/-- The affine formula packages the local gradient and cross-circle reference
calculations in one identity. -/
def vertexAffineEnergy (δ : ℝ) (index : ℤ) (i j : Fin 4) : ℝ :=
  Real.pi * index + vertexContinuationEnergy δ j i

@[simp] theorem vertexAffineEnergy_zero (δ : ℝ) (i j : Fin 4) :
    vertexAffineEnergy δ 0 i j = vertexContinuationEnergy δ j i := by
  simp [vertexAffineEnergy]

/-- Both maximum columns have nonpositive index-zero energy when `δ < π`. -/
theorem vertexContinuationEnergy_maximum_nonpos {δ : ℝ} (hδ : δ < Real.pi)
    (i j : Fin 4) (hi : i = 0 ∨ i = 2) : vertexContinuationEnergy δ j i ≤ 0 := by
  rcases hi with rfl | rfl <;> fin_cases j <;>
    simp [vertexContinuationEnergy, vertexMaximumIndicator] <;> linarith

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {form : SmoothTwoForm I M} {D₀ : StripData form} {D : ContinuationData form}
  {L₀ L₁ : Set M} {K : Type} [AddCommMonoid K] [One K]
  (x : Fin 4 → HamiltonianChord D₀ L₀ L₁)


/-- The maximum columns are constructed from actual finite continuation
counts. The relative index/area calculation is the displayed energy premise;
the desired column identities and zero-energy uniqueness are conclusions. -/
theorem nativeVertexContinuation_maximum_columns
    (index : ∀ i j, NativeContinuationTrajectory (D := D) x i j → ℤ)
    [∀ i j, Fintype (indexZeroContinuation x index i j)]
    (weight : ∀ {i j}, NativeContinuationTrajectory (D := D) x i j → K)
    (hH : ∀ z p, D.hamiltonian (z, p) = D₀.hamiltonian (z.2, p))
    (hx : Injective x) {δ : ℝ} (hδ : δ < Real.pi)
    (henergy : ∀ i, i = 0 ∨ i = 2 → ∀ j (u : NativeContinuationTrajectory (D := D) x i j),
      index i j u = 0 → u.energy = vertexContinuationEnergy δ j i)
    (hindex : ∀ i, i = 0 ∨ i = 2 →
      index i i (stationaryContinuationStrip D₀ D hH (x i)) = 0)
    (hweight : ∀ i, i = 0 ∨ i = 2 →
      weight (stationaryContinuationStrip D₀ D hH (x i)) = 1) :
    (∀ j, nativeContinuationCount x index weight j 0 = if j = 0 then 1 else 0) ∧
    (∀ j, nativeContinuationCount x index weight j 2 = if j = 2 then 1 else 0) := by
  have hcolumn (i : Fin 4) (hi : i = 0 ∨ i = 2) :=
    nativeContinuationCount_column x index weight hH hx i
      (fun j u hu ↦ (henergy i hi j u hu).trans_le
        (vertexContinuationEnergy_maximum_nonpos hδ i j hi))
      (hindex i hi) (hweight i hi)
  exact ⟨hcolumn 0 (Or.inl rfl), hcolumn 2 (Or.inr rfl)⟩

/-- The affine native energy-index formula supplies both maximum columns
without an independent index-parity hypothesis. -/
theorem nativeVertexContinuation_maximum_columns_of_affineEnergy
    (index : ∀ i j, NativeContinuationTrajectory (D := D) x i j → ℤ)
    [∀ i j, Fintype (indexZeroContinuation x index i j)]
    (weight : ∀ {i j}, NativeContinuationTrajectory (D := D) x i j → K)
    (hH : ∀ z p, D.hamiltonian (z, p) = D₀.hamiltonian (z.2, p))
    (hx : Injective x) {δ : ℝ} (hδ : δ < Real.pi)
    (henergy : ∀ i, i = 0 ∨ i = 2 → ∀ j (u : NativeContinuationTrajectory (D := D) x i j),
      u.energy = vertexAffineEnergy δ (index i j u) i j)
    (hindex : ∀ i, i = 0 ∨ i = 2 →
      index i i (stationaryContinuationStrip D₀ D hH (x i)) = 0)
    (hweight : ∀ i, i = 0 ∨ i = 2 →
      weight (stationaryContinuationStrip D₀ D hH (x i)) = 1) :
    (∀ j, nativeContinuationCount x index weight j 0 = if j = 0 then 1 else 0) ∧
    (∀ j, nativeContinuationCount x index weight j 2 = if j = 2 then 1 else 0) := by
  apply nativeVertexContinuation_maximum_columns x index weight hH hx hδ
    (fun i hi j u hu ↦ ?_) hindex hweight
  simpa only [hu, vertexAffineEnergy_zero] using henergy i hi j u

end JainFirst.Pairwise
