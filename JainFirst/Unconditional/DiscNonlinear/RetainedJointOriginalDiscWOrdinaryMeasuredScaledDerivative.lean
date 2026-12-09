module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryMeasuredDerivative
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckCoeffFibreAlgebra

/-! The derivative of the literal ordinary W section also uses the
very same scaled finite coefficient functions as its nonlinear value. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace DiscSpliceCutoff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (s : Finset E)
  (c : RetainedOrdinaryDiscCarrier P s) (node ε : ℝ) (hε : 0 < ε)

local notation "Aₓ" => retainedNativeDiscAxes G φ axes εL s
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "D₀" => P.data s
local notation "mₓ" => ordinaryDiscFaceCore c.2.2 node hε
local notation "Tₓ" => ((W.ordinary s).frames c).transport node ε hε
local notation "Qₓ" => W.ordinaryMeasured s c node ε hε
local notation "aₓ" => faceSourceFactor c.2.1 node ε
local notation "μa" => faceConformalMeasure c.2.1 node ε
local notation "X" => FaceConformalW1p c.2.1 node ε δ (Qₓ).native.chart.planes
local notation "Jₓ" => (P.data s).complexStructure

theorem ordinaryMeasured_derivative_ae_scaled_finiteCoefficients
    (hw : StageWeight G φ P δ) (hDomains : W.PhysicalDomains) (b : X) :
    ((Qₓ).derivative b : Point → Fibre) =ᵐ[μa] fun z ↦
      let j : RoundGraphSpatialJetFeatures E := mixedStageCompatibleCoreSpatialJetAt G Aₓ mₓ Tₓ z
      let Y : RoundGraphSpatialJetFeatures E × ℝ := ((j.1,(aₓ z • j.2.1,aₓ z • j.2.2)),aₓ z)
      let J := (Qₓ).measuredJets b z
      J.2.1 + nativeDiscScaledSpatialPrincipal G φ Aₓ mₓ Jₓ (Y,0) J.2.2 +
        fderiv ℝ (fun v : Fibre ↦ nativeDiscScaledSpatialZeroth G φ Aₓ mₓ Jₓ (Y,v)) 0 J.1 := by
  let Q := Qₓ
  filter_upwards [ordinaryMeasured_derivative_ae_actual_slots W s c node ε hε hw hDomains b]
    with z hz
  let j : RoundGraphSpatialJetFeatures E := mixedStageCompatibleCoreSpatialJetAt G Aₓ mₓ Tₓ z
  let Y : RoundGraphSpatialJetFeatures E × ℝ := ((j.1,(aₓ z • j.2.1,aₓ z • j.2.2)),aₓ z)
  let R (v : Fibre) := mixedStageCompatibleCoreSpatialZerothResidual G φ Aₓ mₓ Jₓ (j,v)
  have hG : nativeDiscScaledSpatialPrincipal G φ Aₓ mₓ Jₓ (Y,0) =
      mixedStageCompatibleCoreSpatialPrincipal G φ Aₓ mₓ Jₓ (j,0) :=
    nativeDiscScaledSpatialPrincipal_eq G φ Aₓ mₓ Jₓ (aₓ z) j 0
  have hZ : fderiv ℝ (fun v : Fibre ↦ nativeDiscScaledSpatialZeroth G φ Aₓ mₓ Jₓ (Y,v)) 0 =
      aₓ z • fderiv ℝ R 0 :=
    nativeDiscScaledSpatial_fderiv_fibre_eq G φ Aₓ mₓ Jₓ (aₓ z) j 0
  change (Q.derivative b : Point → Fibre) z =
    (Q.measuredJets b z).2.1 +
      nativeDiscScaledSpatialPrincipal G φ Aₓ mₓ Jₓ (Y,0) (Q.measuredJets b z).2.2 +
      fderiv ℝ (fun v : Fibre ↦ nativeDiscScaledSpatialZeroth G φ Aₓ mₓ Jₓ (Y,v)) 0
        (Q.measuredJets b z).1
  rw [hG,hZ]
  simpa only [smul_apply,R] using hz

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ordinaryMeasured_derivative_ae_scaled_finiteCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinaryMeasured_derivative_ae_scaled_finiteCoefficients

end JainFirst.Unconditional.DiscNonlinear
