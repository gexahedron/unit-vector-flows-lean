module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffOperator
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryMeasuredDerivative

/-! Apply the cutoff to the actual ordinary row of the same W already
chosen, at its existing attaching side and node, including the base
stage. The principal and zeroth terms come from its actual physical
frame jet; neither is supplied independently of the W. -/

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
set_option maxHeartbeats 1100000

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
local notation "χ" => DiscSpliceCutoff.physicalCutoff c.2.1 node
local notation "hχ" => DiscSpliceCutoff.physicalCutoff_contDiff c.2.1 node
local notation "Atrans" => DiscSpliceCutoff.physicalTransition c.2.1 node

theorem ordinaryMeasured_physicalCutoffCommutator
    (hw : StageWeight G φ P δ) (hDomains : W.PhysicalDomains)
    {C D B : ℝ} (hD₀ : 0 ≤ D) (hB₀ : 0 ≤ B)
    (hC : ∀ z ∈ Floer.openStrip, ‖χ z‖ + ‖fderiv ℝ χ z‖ ≤ C)
    (hD : ∀ᵐ z ∂μa, z ∈ Atrans → aₓ z * ‖fderiv ℝ χ z‖ ≤ D)
    (hB : ∀ᵐ z ∂μa, z ∈ Atrans → ‖Gₓ (jₓ z,0)‖ ≤ B) :
    ‖(Qₓ).measuredCutoffCommutator χ hχ hC‖ ≤ D * (1 + B) ∧
    ∀ b : X, ((Qₓ).measuredCutoffCommutator χ hχ hC b : Point → Fibre) =ᵐ[μa] fun z ↦
      (aₓ z * fderiv ℝ χ z (1,0)) • (((Qₓ).measuredJets b) z).1 +
      (aₓ z * fderiv ℝ χ z (0,1)) • Gₓ (jₓ z,0) ((((Qₓ).measuredJets b) z).1) := by
  let J₀ : Point → Fibre →L[ℝ] Fibre := fun z ↦ Gₓ (jₓ z,0)
  let S₀ : Point → Fibre →L[ℝ] Fibre := fun z ↦
    aₓ z • fderiv ℝ (fun v : Fibre ↦ Zₓ (jₓ z,v)) 0
  have hSlots (b : X) : ((Qₓ).derivative b : Point → Fibre) =ᵐ[μa] fun z ↦
      (((Qₓ).measuredJets b) z).2.1 + J₀ z ((((Qₓ).measuredJets b) z).2.2) +
        S₀ z ((((Qₓ).measuredJets b) z).1) := by
    simpa only [J₀,S₀,smul_apply] using
      ordinaryMeasured_derivative_ae_actual_slots W s c node ε hε hw hDomains b
  exact ⟨(Qₓ).norm_physicalCutoffCommutator_le J₀ S₀ hSlots hD₀ hB₀ hC hD hB,
    fun b ↦ (Qₓ).measuredCutoffCommutator_ae J₀ S₀ hSlots χ hχ hC b⟩

/-- Use the uniform physical cutoff bound from the existing W multiplier.
Only the exact principal bound on its actual transition remains as an
operator input; a separate gradient claim is not needed for this cutoff. -/
theorem ordinaryMeasured_physicalCutoffCommutator_le_of_principal
    (hw : StageWeight G φ P δ) (hDomains : W.PhysicalDomains)
    {C B : ℝ} (hC₀ : 0 ≤ C) (hB₀ : 0 ≤ B)
    (hC : ∀ z ∈ Floer.openStrip, ‖χ z‖ + ‖fderiv ℝ χ z‖ ≤ C)
    (hB : ∀ᵐ z ∂μa, z ∈ Atrans → ‖Gₓ (jₓ z,0)‖ ≤ B) :
    ‖(Qₓ).measuredCutoffCommutator χ hχ hC‖ ≤ C * (1 + B) := by
  have hAC : μa ≪ μ := by
    rw [faceConformalMeasure_exact c.2.1 node hε]
    exact withDensity_absolutelyContinuous _ _
  have hD : ∀ᵐ z ∂μa, z ∈ Atrans → aₓ z * ‖fderiv ℝ χ z‖ ≤ C := by
    filter_upwards [Floer.openStrip_ae.filter_mono hAC.ae_le] with z hz _
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (faceSourceFactor_bounds c.2.1 node hε z).2).trans
      ((le_add_of_nonneg_left (norm_nonneg (χ z))).trans (hC z hz))
  exact (ordinaryMeasured_physicalCutoffCommutator W s c node ε hε hw hDomains
    hC₀ hB₀ hC hD hB).1

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ordinaryMeasured_physicalCutoffCommutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinaryMeasured_physicalCutoffCommutator

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ordinaryMeasured_physicalCutoffCommutator_le_of_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinaryMeasured_physicalCutoffCommutator_le_of_principal

end JainFirst.Unconditional.DiscNonlinear
