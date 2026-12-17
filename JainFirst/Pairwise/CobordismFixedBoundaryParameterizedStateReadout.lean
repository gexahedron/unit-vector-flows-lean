module

public import JainFirst.Pairwise.CobordismFixedBoundaryParameterizedResidual
public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteStateReadout
import all JainFirst.Pairwise.CobordismFixedBoundaryParameterizedResidual
import all JainFirst.Pairwise.CobordismFixedBoundaryFiniteResidual
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import all JainFirst.NativeInterface.V2.Strips

/-! Physical readouts for a normed-parameter family on the same
fixed-boundary state chart. The pointwise state calculus is independent
of the parameter dimension and is evaluated at the actual datum. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 120000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local instance normedStateReadoutFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {u₀ : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u₀}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix}

local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

local instance normedStateReadoutFeaturesAddGroup : NormedAddCommGroup Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance normedStateReadoutFeaturesSpace : NormedSpace ℝ Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance normedStateReadoutJetsAddGroup : NormedAddCommGroup Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance
local instance normedStateReadoutJetsSpace : NormedSpace ℝ Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance


namespace CobordismFixedBoundarySpatialSectionData

variable {P : Type}
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
  (B : P → StripData form)

/-- At the actual current parameter the principal coefficient agrees
throughout the original chart, not only along the centre. -/
theorem supportedParameterizedPrincipal_eq_referenceAt (a₀ : P)
    (hRef : ∀ q : ℝ × M, (B a₀).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q)
    (p : Jets × E) : C.supportedParameterizedPrincipal B (a₀,p) = C.principal p := by
  let B' : (Fin 1 → ℝ) → StripData form := fun _ ↦ B a₀
  exact C.supportedFinitePrincipal_reference B' hRef p

/-- At the actual current parameter the zero-order coefficient agrees
at every displacement of the original chart. -/
theorem supportedParameterizedZerothResidual_eq_referenceAt (a₀ : P)
    (hRef : ∀ q : ℝ × M, (B a₀).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q)
    (p : Jets × E) : C.supportedParameterizedZerothResidual B (a₀,p) = C.zerothResidual p := by
  let B' : (Fin 1 → ℝ) → StripData form := fun _ ↦ B a₀
  exact C.supportedFiniteZerothResidual_reference B' hRef p

/-- Equality of native coefficients at the very same tube point freezes
the full nonlinear coefficient slots independently of parameter dimension. -/
theorem supportedParameterizedCoefficients_frozenAt (a a₀ : P) (z : Point) (hz : z ∈ closedStrip)
    (v : E) (hv : v ∈ ball 0 T.radius)
    (hJ : (B a).complexStructure.tangentEndomorphism (z.2,T.tube ((stripParameter z.1, chordParameter z.2),v)) =
      (B a₀).complexStructure.tangentEndomorphism (z.2,T.tube ((stripParameter z.1, chordParameter z.2),v))) :
    C.supportedParameterizedPrincipal B (a,C.background z,v) =
        C.supportedParameterizedPrincipal B (a₀,C.background z,v) ∧
    C.supportedParameterizedZerothResidual B (a,C.background z,v) =
        C.supportedParameterizedZerothResidual B (a₀,C.background z,v) := by
  let x := T.tube ((stripParameter z.1,chordParameter z.2),v)
  have he : spatialAmbientStructure i C.normalize (B a).complexStructure (z.2, i x) =
      spatialAmbientStructure i C.normalize (B a₀).complexStructure (z.2, i x) := by
    unfold spatialAmbientStructure
    change (mfderiv I 𝓘(ℝ, W) i (C.normalize (i x))).comp
        (((B a).complexStructure.tangentEndomorphism (z.2, C.normalize (i x))).comp
          (mfderiv 𝓘(ℝ, W) I C.normalize (i x))) = _
    rw [C.normalize_left x, hJ]
  have h := C.finiteState_timedValue z hz v hv
  constructor
  · unfold supportedParameterizedPrincipal cobordismFixedBoundary_principal
    rw [h,he]
  · unfold supportedParameterizedZerothResidual cobordismFixedBoundary_zerothResidual
    rw [h,he]

/-- At a displaced smooth state, both derivative slots and the
unfactored residual are the same original physical equation. -/
theorem supportedParameterizedStateResidual_eq_physical
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u₀) closedStrip)
    (a : P) (hZero : ∀ t x, (B a).hamiltonian (t,x) = 0)
    (ξ : Point → E) (b : StripW1p δ planes 4) (hb : b ∈ C.S.region)
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hjet : (b.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ)
    (hMargin : ∀ z ∈ closedStrip, ξ z ∈ ball 0 T.radius)
    {z : Point} (hz : z ∈ openStrip) :
    fderivWithin ℝ ξ closedStrip z ds +
      C.supportedParameterizedPrincipal B (a,C.background z,ξ z) (fderivWithin ℝ ξ closedStrip z dt) +
      C.supportedParameterizedZerothResidual B (a,C.background z,ξ z) =
    (C.S.frame b z) (stripResidual (B a) (C.S.map b) z) := by
  let B' : (Fin 1 → ℝ) → StripData form := fun _ ↦ B a
  exact C.supportedFiniteStateResidual_eq_physical B' hu 0 hZero ξ b hb hξ hjet hMargin hz

end CobordismFixedBoundarySpatialSectionData

end JainFirst.Pairwise
