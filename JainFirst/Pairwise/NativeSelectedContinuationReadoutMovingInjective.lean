module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionReadout
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# Draft: retained moving readout injectivity on the original full ball

UNCOMPILED SOURCE-ONLY DESIGN, outside all manifests and acceptance.
This is the arbitrary-displacement version of the injectivity part of
continuationPhysicalReadout_centerFiniteDomain. It uses the same compact
readout and the existing opposite-time ambient gauge derivative. No frame
bound, smaller radius, replacement compact tube, or new gauge is assumed.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => (Point × (ℝ × Base))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

theorem movingReadout_fibre_injective
    {j₀ : SmoothEmbedding I₀ I ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ I ∞ N₁ Target}
    {u : C(Square, Target)} (F : CobordismFixedBoundaryAmbientFrame incl u)
    (T : CobordismFixedBoundaryCompactTube incl j₀ j₁ u F.matrix)
    (c : C(ChordInterval, ℝ)) (q : Square)
    {v : Fibre} (hv : v ∈ ball 0 T.radius) :
    Injective (fiberDerivative (continuationPhysicalReadout W T.smoothReadout)
      (compactContinuationPhysicalFeature forward c
        (cobordismFixedBoundaryFeature incl u F.matrix) q, v)) := by
  let f := cobordismFixedBoundaryFeature incl u F.matrix q
  let x := compactContinuationPhysicalFeature forward c
    (cobordismFixedBoundaryFeature incl u F.matrix) q
  let g := continuationPhysicalReadout W T.smoothReadout
  let m : A → A := planarGaugeAmbientMotion W (taperedGaugeClock forward q)
  have hf := hasFDerivAt_fiberDerivative T.smoothReadout
    (T.readout_smooth.differentiable (by simp) (f, v))
  have hg := hasFDerivAt_fiberDerivative g
    ((contDiff_continuationPhysicalReadout W T.readout_smooth).differentiable (by simp) (x, v))
  have hm : ContDiff ℝ ∞ m :=
    (contDiff_planarGaugeAmbientMotion W).comp (contDiff_const.prodMk contDiff_id)
  have hcomp := (hm.differentiable (by simp) (T.smoothReadout (f, v))).hasFDerivAt.comp v hf
  have he : fiberDerivative g (x, v) =
      (fderiv ℝ m (T.smoothReadout (f, v))).comp
        (fiberDerivative T.smoothReadout (f, v)) := by
    simpa only [fiberDerivative] using hg.unique hcomp
  exact he.symm ▸ (injective_fderiv_planarGaugeAmbientMotion W _ _).comp
    (T.readout_deriv_injective q v hv)

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
