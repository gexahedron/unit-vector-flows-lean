module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWTrinePhysicalCoefficientReadback
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredCentreCoefficientFlatten

/-! The flat measured target offset of the original local-S row, with
the true fixed-midpoint scaled zeroth coefficient and literal compact
insertion support. No new source or target frame is constructed. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti WithLp
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (j : RetainedOriginalTrineDiscCarrier F aL) (node : ℝ)

local notation "Point" => ℝ × ℝ
local notation "Fibre" => TrineArcFibre
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "side" => j.2.1

/-- The actual local-S Q.eq(0) in the fixed strip measure is the original
weighted scaled zeroth term times the inverse square-root conformal
factor on the physical insertion support, and zero elsewhere. -/
theorem trineMeasured_centre_flatten_ae_fixed_scaledZ
    (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains)
    {ε : ℝ} (hε : 0 < ε) :
    let Q := W.trineMeasured j.1 j.2.1 j.2.2 node ε hε
    ((faceConformalLpIsometry side node hε (Q.equation 0) :
      StripLp (E := Fibre) 4) : Point → Fibre) =ᵐ[ν]
      (discCentreInsertionSupport side node).indicator (fun z ↦
        (faceSqrtFactor side node ε z)⁻¹ • (Real.exp (δ * |z.1|) •
          trineFixedPhysicalZeroth j (trineActualScaledBackground W j node ε hε z,0))) := by
  let Q := W.trineMeasured j.1 j.2.1 j.2.2 node ε hε
  let β := trineActualScaledBackground W j node ε hε
  let G₀ := trineFixedPhysicalPrincipal j
  let Z₀ := trineFixedPhysicalZeroth j
  have hEq := W.trinePhysicalEquation_ae_fixed_midpoint hεL hπ hW j node ε hε
  have hRead := Q.equation_centre_ae_zeroth_of_actual_measured_coefficients β G₀ Z₀ hEq
  exact Q.equation_centre_flatten_isometry_ae_indicator_of_measured
    isSymplectic_trineProductForm.isNondegenerate (fibreDisc j.2.2) rfl _ hRead

/-- info: 'JainFirst.Unconditional.DiscNonlinear.trineMeasured_centre_flatten_ae_fixed_scaledZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trineMeasured_centre_flatten_ae_fixed_scaledZ

end JainFirst.Unconditional.DiscNonlinear
