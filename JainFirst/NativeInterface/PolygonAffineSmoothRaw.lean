module

public import JainFirst.NativeInterface.PolygonSpatialSection
public import JainFirst.NativeInterface.PolygonMeasureDensity

/-! The literal weighted first jet and affine coefficient representative
are continuous for each genuine smooth state. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {d : Domain n} {S : SobolevData}

/-- Both original source-direction slots and the same weight remain continuous
after reading the raw jet on the punctured closed source. -/
theorem continuousOn_weightedJet (hS : S.Valid d) {ξ : ℂ → E}
    (hξ : ContDiffOn ℝ ∞ ξ d.surface) :
    ContinuousOn (weightedJet S d ξ) d.surface := by
  have hd := hξ.continuousOn_fderivWithin d.uniqueDiffOn_surface (by simp)
  exact hS.2.2.1.continuousOn.smul
    (hξ.continuousOn.prodMk
      ((hd.clm_apply hS.1.continuousOn).prodMk (hd.clm_apply hS.2.1.continuousOn)))

variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [TopologicalSpace Z]

/-- The exact three terms used by the affine section on a smooth input. -/
theorem continuousOn_polygonAffineSmoothRaw (hS : S.Valid d) {ξ : ℂ → E}
    (hξ : ContDiffOn ℝ ∞ ξ d.surface) {A : Z → (E × E × E) →L[ℝ] E}
    {C : Z → ℝ →L[ℝ] E} {H : Z → Y →L[ℝ] (ℝ →L[ℝ] E)}
    {U : Set Z} (hA : ContinuousOn A U) (hC : ContinuousOn C U) (hH : ContinuousOn H U)
    {q : ℂ → Z} (hq : ContinuousOn q d.surface) (hqU : MapsTo q d.surface U)
    {χ : ℂ → ℝ} (hχ : ContinuousOn χ d.surface) (param : Y) :
    ContinuousOn (fun w ↦ A (q w) (weightedJet S d ξ w) +
      C (q w) (S.weight w * χ w) + H (q w) param (S.weight w * χ w)) d.surface := by
  have hWindow := hS.2.2.1.continuousOn.mul hχ
  have hBase := (hA.comp hq hqU).clm_apply (continuousOn_weightedJet hS hξ)
  have hShift := (hC.comp hq hqU).clm_apply hWindow
  have hP : ContinuousOn (fun _ : ℂ ↦ param) d.surface := continuousOn_const
  have hSeed := ((hH.comp hq hqU).clm_apply hP).clm_apply hWindow
  exact (hBase.add hShift).add hSeed

end JainFirst.NativeInterface
