module

public import JainFirst.PolygonFredholmCappingCore
public import JainFirst.PolygonFredholmStripRellich
import all JainFirst.PolygonFredholmCapping

/-!
# Capping errors read in the completed strip source

The local compactness premise of the earlier capping-core theorem is discharged for
bounded readings into the existing strip Sobolev completion. The remaining hypotheses
are the actual bounded excision coordinates, the boundary loop, a compact bulk error,
end coefficient decay, and the exact excision formula on the dense smooth core.

No principal derivative error is absorbed into the compact terms. Straightening the
actual curved tangent boundary conditions into these strip readings remains required.
-/

public noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped BigOperators ENNReal NNReal

namespace JainFirst.PolygonFredholm

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
  {hp : 2 < p} {m : ℕ} {B F : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Completed strip readings discharge the local Rellich clause of the exact capping
comparison. The bounded coordinate maps and the geometric excision formula remain explicit. -/
theorem CappingData.compactComparison_of_strip_sobolev_errors
    (C : CappingData hp m B F)
    (hloop : DiscSobolev.IsC1TotallyRealBoundary (DiscSobolev.circlePlanes C.boundaryLoop))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] (F₀ F₁ : ι → Submodule ℝ V)
    (R : ∀ j, (C.fixedSource × C.capSource) →L[ℝ]
      StripGluing.Sobolev.W1p (F₀ j) (F₁ j) p)
    (a : ι → Lp (V →L[ℝ] (Fin C.rank → ℂ)) ∞ TauCeti.StripSobolev.stripMeasure)
    (insert : ι → Lp (Fin C.rank → ℂ) p TauCeti.StripSobolev.stripMeasure →L[ℝ]
      DiscSobolev.DiscLp (Fin C.rank → ℂ) p)
    (bulk : (C.fixedSource × C.capSource) →L[ℝ]
      DiscSobolev.DiscLp (Fin C.rank → ℂ) p)
    (hbulk : IsCompactOperator bulk)
    (c κ : ι → ℝ) (hc : ∀ j, 0 ≤ c j) (hκ : ∀ j, 0 < κ j)
    (hdecay : ∀ j, ∀ᵐ z ∂TauCeti.StripSobolev.stripMeasure,
      ‖a j z‖ ≤ c j * Real.exp (-κ j * |z.1|))
    (S : Submodule ℝ (C.fixedSource × C.capSource))
    (hS : Dense (S : Set (C.fixedSource × C.capSource)))
    (hformula : ∀ b ∈ S,
      C.discTargetEquiv (C.fixedOperator.prodMap C.capOperator b) -
        C.discOperator (C.discSourceEquiv b) = bulk b + ∑ j, insert j
          (Lp.operatorMultiplication p (a j)
            (StripGluing.Sobolev.valueL (F₀ j) (F₁ j) p (R j b)))) :
    C.CompactComparison := by
  apply C.compactComparison_of_decaying_end_errors hloop
    (fun _ ↦ TauCeti.StripSobolev.stripMeasure)
    (fun j ↦ (StripGluing.Sobolev.valueL (F₀ j) (F₁ j) p).comp (R j))
    a insert bulk hbulk _ c κ hc hκ hdecay S hS hformula
  intro j n
  simpa only [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.coe_comp,
    Function.comp_assoc] using
    (isCompactOperator_strip_value_window (F₀ j) (F₁ j) hp n).comp_clm (R j)

end JainFirst.PolygonFredholm
