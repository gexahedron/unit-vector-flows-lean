module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedReference
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactOperatorCoefficients
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactLimitReadout
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficientTail
public import JainFirst.Unconditional.ContinuationActualIndex.ActualCompactPrincipalReadback
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame
import all JainFirst.Pairwise.NativeSelectedContinuationFredholmCertifiedFrame
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.CobordismFixedBoundaryCompactTube
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.StripDomain
import all JainFirst.Unconditional.ContinuationActualIndex.CompactifiedFredholm

/-!
# Compactify the principal of the actual finite-neck section

Use the original compact feature, source clock, retraction, physical
tube and ambient frame. No extension principle for an arbitrary chart
is required. The finite-background limit lemma applies at an ordinary
point of the strip by continuity. The closed-width equality then follows
by continuity, not by inserting a boundary derivative in an interior
readout lemma.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuation
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  NativeSelectedContinuationSection
  NativeSelectedContinuationFredholm
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 16000000

open JainFirst.Floer.V4.StripProductTransport
open JainFirst.Unconditional.ContinuationActualIndex

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
attribute [local instance] compactTailJetNormedSpace compactTailJetModule
  compactTailJetFibreNormedSpace compactTailJetFibreModule

variable {Edge : Type} [Fintype Edge]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData (sphereProductForm (Dart Edge))}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : HilbertParameters} {p₀ : ℝ × HilbertParameters}
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {δ : ℝ}

local notation "Fibre" => Dart Edge → R²
local notation "Feature" => CompactReadoutFeature (Dart Edge)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart Edge)
local notation "Endo" => Fibre →L[ℝ] Fibre
local notation "Ambient" => Dart Edge → Vec3
namespace RetainedCompactSectionConstruction

variable {input output : C(ChordInterval, Dart Edge → UnitSphere)}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- In the actual retained model the original symbol is the pullback of
the compatible square defined by the packet's own physical frame. -/
theorem finiteNeck_original_square_principal
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ)
    (C : CertifiedFixedSphereProductReadout j₀ j₁ u δ (|p₀.1| + 2))
    (hP : P.reference = C.toRetainedFixedSphereProductReadout.toFixedSphereProductReadout) :
    let data := selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2
    ∃ J : C(Square, AlmostComplexStructure Fibre),
      (∀ a, J a = (data.targetStructure (C.clock (C.compactFeature a)) (u.map a)).transport
        (C.ambientFrame.frame a).symm.toLinearEquiv) ∧
      (∀ a, (modelSymplecticForm u.map).Compatible (J a)) ∧
      ContDiffOn ℝ ∞ (fun z : Point ↦ (stripMap J z).toLinearMap.toContinuousLinearMap)
        Floer.closedStrip ∧
      ∀ z ∈ Floer.closedStrip, P.statePrincipal z =
        (stripMap J z).toLinearMap.toContinuousLinearMap := by
  let data := selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2
  let hω := (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate
  let T := C.physicalCompactTube
  have hv (a : Square) :
      C.readout (C.compactFeature a, 0) = incl (u.map a) ∧
      vertical C.readout (C.compactFeature a, 0) = C.ambientFrame.matrix a := by
    let x := cobordismFixedBoundaryFeature incl u.map C.ambientFrame.matrix a
    have he : (fun v : Fibre ↦ C.readout (C.compactFeature a, v)) =
        fun v ↦ T.smoothReadout (x, v) :=
      congrArg₂ (fun (R : Feature × Fibre → Ambient) (χ : C(Square, Feature)) ↦
        fun v : Fibre ↦ R (χ a, v)) C.readout_eq_compact C.compactFeature_eq
    have hQ := hasFDerivAt_fiberDerivative C.readout
      (C.readout_smooth.differentiable (by simp) (C.compactFeature a, 0))
    have hT := hasFDerivAt_fiberDerivative T.smoothReadout
      (T.readout_smooth.differentiable (by simp) (x, 0))
    change HasFDerivAt (fun v : Fibre ↦ C.readout (C.compactFeature a, v))
      (fiberDerivative C.readout (C.compactFeature a, 0)) 0 at hQ
    rw [he] at hQ
    have h0 := T.exact_readout a 0 (mem_ball_self T.radius_pos)
    rw [T.center_eq] at h0
    refine ⟨(congrFun he 0).trans h0.symm, ?_⟩
    change fiberDerivative C.readout (C.compactFeature a, 0) = _
    exact (hQ.unique hT).trans (T.center_deriv a)
  have hForm (a : Square) :
      (hω.symplecticFormAt (u.map a)).transport (C.ambientFrame.frame a).symm.toLinearEquiv =
        modelSymplecticForm u.map := by
    rw [C.frame_eq_transport]
    apply SymplecticForm.toBilinForm_injective
    ext v w
    change (hω.symplecticFormAt (u.map a)).transport
      (C.transport.tangentFromModel a).symm.toLinearEquiv v w = _
    rw [SymplecticForm.transport_apply, SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
    exact tangentFromModel_eval₂ u.map C.transport a v w
  have hχ : ContDiffOn ℝ ∞ (stripMap C.compactFeature) Floer.closedStrip := by
    rw [← C.feature_eq_stripMap]
    exact C.feature_smooth
  obtain ⟨J,hComp,hActual,hExact,hJs⟩ :=
    exists_actualCompactPrincipal_of_literalReadout data hω incl C.normalize
      C.ambientDomain_open C.normalize_smooth C.inclusion_mem C.normalize_leftInverse
      u.map C.compactFeature C.clock C.clock_smooth C.readout C.readout_smooth
      (fun a ↦ (hv a).1) C.ambientFrame.frame
      (fun a v ↦ (congrArg (fun L : Fibre →L[ℝ] Ambient ↦ L v)
        (hv a).2).trans (C.ambientFrame.matrix_eq a v)) (modelSymplecticForm u.map) hForm hχ
  let Φ (z : Point) : Endo := (stripMap J z).toLinearMap.toContinuousLinearMap
  have hSmooth : ContDiffOn ℝ ∞ Φ Floer.closedStrip := hJs
  have hOpen : EqOn P.statePrincipal Φ Floer.openStrip := by
    rintro ⟨s,t⟩ (ht : t ∈ Ioo (0 : ℝ) 1)
    have hst : Continuous (fun r : ℝ ↦ (r,t)) := continuous_id.prodMk continuous_const
    have hβ : Tendsto (fun r : ℝ ↦ P.reference.background (r,t)) (𝓝 s)
        (𝓝 (P.reference.background (s,t))) :=
      (P.reference.background.continuous.comp hst).tendsto s
    refine (P.limit_eq_physicalReadout ht (P.reference.background (s,t)) hβ).1.trans ?_
    rw [hP]
    change NativeSelectedContinuationSection.principal C.readout C.clock
      (continuationSpatialAmbientStructure incl C.normalize data.complexStructure)
      (p₀.2,C.background (s,t),0) = _
    rw [C.background_jet (s,t) (Ioo_subset_Icc_self ht), C.feature_eq_stripMap]
    exact hExact (stripParameter s,chordParameter t)
      (fderivWithin ℝ (stripMap C.compactFeature) Floer.closedStrip (s,t)) p₀.2
  have hDense : Floer.closedStrip ⊆ closure Floer.openStrip := by
    have h₀ : Floer.openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by ext z; simp [Floer.openStrip]
    have h₁ : Floer.closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by ext z; simp [Floer.closedStrip]
    rw [h₀, closure_prod_eq, closure_univ, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), h₁]
  have hClosed : EqOn P.statePrincipal Φ Floer.closedStrip :=
    hOpen.of_subset_closure P.statePrincipal_smooth.continuousOn hSmooth.continuousOn
      (fun _ hz ↦ Ioo_subset_Icc_self hz) hDense
  exact ⟨J,hActual,hComp,hSmooth,fun _ hz ↦ hClosed hz⟩

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.finiteNeck_original_square_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteNeck_original_square_principal

end RetainedCompactSectionConstruction
end JainFirst.Pairwise.NativeRelativeContinuationSection
