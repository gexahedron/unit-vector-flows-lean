module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWDomains
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscOrdinaryExactBackground
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscCoefficientDomainLift
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSuppliedPairPlanesReadback

/-! The true ordinary derivative on the retained measured W. The
unscaled finite background records below are paired with both *measured*
source jets and the corresponding actual scaled coefficient defect. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 65000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (s : Finset E)
  (c : RetainedOrdinaryDiscCarrier P s) (node ε : ℝ) (hε : 0 < ε)

local notation "Aₓ" => retainedNativeDiscAxes G φ axes εL s
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "mₓ" => ordinaryDiscFaceCore c.2.2 node hε
local notation "Tₓ" => ((W.ordinary s).frames c).transport node ε hε
local notation "Qₓ" => W.ordinaryMeasured s c node ε hε
local notation "aₓ" => faceSourceFactor c.2.1 node ε
local notation "μa" => faceConformalMeasure c.2.1 node ε
local notation "X" => FaceConformalW1p c.2.1 node ε δ (Qₓ).native.chart.planes
local notation "Jₓ" => (P.data s).complexStructure
local notation "Gₓ" => mixedStageCompatibleCoreSpatialPrincipal G φ Aₓ mₓ Jₓ
local notation "Zₓ" => mixedStageCompatibleCoreSpatialZerothResidual G φ Aₓ mₓ Jₓ
local notation "jₓ" => mixedStageCompatibleCoreSpatialJetAt G Aₓ mₓ Tₓ

/-- Original finite coefficient context of this literal ordinary measured
row. It retains exact same W, native tube, and actual closed-strip jets. -/
theorem ordinaryMeasured_native_coefficient_context
    (hw : StageWeight G φ P δ) (hDomains : W.PhysicalDomains) :
    ∃ (bg : Point →ᵇ RoundGraphSpatialJetFeatures E) (U : Set (RoundGraphSpatialJetFeatures E)),
      IsOpen U ∧
      ContDiffOn ℝ ∞ Gₓ (U ×ˢ ball (0 : Fibre) (Qₓ).native.tube.radius) ∧
      ContDiffOn ℝ ∞ Zₓ (U ×ˢ ball (0 : Fibre) (Qₓ).native.tube.radius) ∧
      bg ∈ boundedCompositionDomain U ∧
      (∀ z ∈ Floer.closedStrip, bg z = jₓ z) ∧
      ∀ z ∈ Floer.openStrip, ∀ v ∈ ball (0 : Fibre) (Qₓ).native.tube.radius,
        Gₓ (bg z,v) = (Qₓ).native.tube.pairPrincipalInFrame (P.data s) z v ∧
        Zₓ (bg z,v) = (Qₓ).native.tube.pairZerothResidualInFrame (P.data s) z v := by
  let Q := Qₓ
  let m := mₓ
  let T := Tₓ
  obtain ⟨U₀,hU₀,hDomain⟩ := hDomains.1 s
  obtain ⟨hRange,hProd⟩ := hDomain c node ε hε
  have hR : Q.native.tube.radius = W.radius :=
    W.ordinaryMeasured_original_radius s c node ε hε
  have hProd' : U₀ c ×ˢ ball (0 : Fibre) Q.native.tube.radius ⊆
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ Aₓ m := by
    rw [hR]
    exact hProd
  have hTube : Q.native.tube.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ Aₓ m T :=
    ((W.ordinary s).rows c node ε hε).property.2.2.1
  have hH := retainedNativeDiscAxes_hamiltonian hw c.1
  obtain ⟨bg,hCompact,hJet⟩ := exists_ordinaryDisc_native_background hH c.2.2 node hε T
  obtain ⟨U,hU,hG,hZ,hBg⟩ := exists_nativeDiscCoefficientDomainLift G φ Aₓ m T Jₓ
    Q.native.tube.radius (U₀ c) (hU₀ c) hRange hProd' bg hCompact
  have hP : Q.native.chart.planes = mixedStageCompatibleCoreSpatialPlanes G φ Aₓ m T :=
    ((W.ordinary s).rows c node ε hε).property.2.1
  have hCoe := nativeDiscSuppliedPairCoefficients_of_plane_eq G φ Aₓ m T (P.data s) δ hH
    Q.native.tube hP hTube (U₀ c) hRange hProd' bg hJet
  exact ⟨bg,U,hU,hG,hZ,hBg,hJet,hCoe⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ordinaryMeasured_native_coefficient_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinaryMeasured_native_coefficient_context

end JainFirst.Unconditional.DiscNonlinear
