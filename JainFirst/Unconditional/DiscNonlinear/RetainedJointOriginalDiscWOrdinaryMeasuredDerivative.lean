module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryCoefficientContext
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredActualCentreDerivative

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

/-- The measured derivative stored in the *same literal chosen Q* has
the original principal coefficient on both measured slots and the
scale factor on the original zeroth fibre derivative. -/
theorem ordinaryMeasured_derivative_ae_actual_slots
    (hw : StageWeight G φ P δ) (hDomains : W.PhysicalDomains) (b : X) :
    ((Qₓ).derivative b : Point → Fibre) =ᵐ[μa] fun z ↦
      (((Qₓ).measuredJets b) z).2.1 +
        Gₓ (jₓ z,0) (((Qₓ).measuredJets b) z).2.2 +
        aₓ z • fderiv ℝ (fun v : Fibre ↦ Zₓ (jₓ z,v)) 0 (((Qₓ).measuredJets b) z).1 := by
  let Q := Qₓ
  obtain ⟨bg,U,hU,hG,hZ,hBg,hJet,hCoe⟩ :=
    ordinaryMeasured_native_coefficient_context W s c node ε hε hw hDomains
  have hRead := Q.derivative_ae_actual_scaled_slots bg U hU Gₓ Zₓ hG hZ hBg hCoe b
  have hAC : μa ≪ μ := by
    rw [faceConformalMeasure_exact c.2.1 node hε]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [hRead, Floer.openStrip_ae.filter_mono hAC.ae_le] with z hz hzOpen
  rw [hJet z (Ioo_subset_Icc_self hzOpen)] at hz
  exact hz

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ordinaryMeasured_derivative_ae_actual_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinaryMeasured_derivative_ae_actual_slots

end JainFirst.Unconditional.DiscNonlinear
