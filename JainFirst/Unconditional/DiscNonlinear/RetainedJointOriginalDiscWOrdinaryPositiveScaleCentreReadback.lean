module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryFinitePhysicalCoefficients
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredCentreCoefficientFlatten

/-! The flat measured target offset of the original ordinary row is the true scaled zeroth coefficient at zero, on the literal compact insertion support. -/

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
set_option maxHeartbeats 2200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (j : RetainedOrdinaryDiscTag P) (node : ℝ)

local notation "D" => Dart E
local notation "Point" => ℝ × ℝ
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "b" => j.2.2.2
local notation "side" => j.2.2.1
local notation "o" => (stripTransportMidpoint,stripTransportMidpoint)
local notation "Aₓ" => retainedNativeDiscAxes G φ axes εL j.1
local notation "m₀" => ordinaryDiscFaceCore b 0 (one_pos : (0:ℝ)<1)

theorem ordinaryMeasured_centre_flatten_ae_fixed_scaledZ
    (hw : StageWeight G φ P δ) (hW : W.PhysicalDomains)
    {ε : ℝ} (hε : 0 < ε) :
    let Q := W.ordinaryMeasured j.1 j.2 node ε hε
    ((faceConformalLpIsometry side node hε (Q.equation 0) :
      StripLp (E := Fibre) 4) : Point → Fibre) =ᵐ[ν]
      (discCentreInsertionSupport side node).indicator (fun z ↦
        (faceSqrtFactor side node ε z)⁻¹ • (Real.exp (δ * |z.1|) •
          ordinaryFixedPhysicalZeroth j (ordinaryActualScaledBackground W j node ε hε z,0))) := by
  let Q := W.ordinaryMeasured j.1 j.2 node ε hε
  let m := ordinaryDiscFaceCore b node hε
  let β := ordinaryActualScaledBackground W j node ε hε
  let G₀ := ordinaryFixedPhysicalPrincipal j
  let Z₀ := ordinaryFixedPhysicalZeroth j
  let X := FaceConformalW1p side node ε δ Q.native.chart.planes
  have hH := retainedNativeDiscAxes_hamiltonian hw j.2.1
  have hm : m.straightened Aₓ o = (m₀).straightened Aₓ o :=
    (ordinaryDiscFace_straightened_transport_midpoint b hH node hε).trans
      (ordinaryDiscFace_straightened_transport_midpoint b hH 0 one_pos).symm
  obtain ⟨hG,hZ⟩ := nativeDiscScaledSpatialCoefficients_eq_of_midpoint
    G φ Aₓ m m₀ (P.data j.1).complexStructure hm
  have hEq (d : X) (hd : d ∈ Q.region) :
      (Q.equation d : Point → Fibre) =ᵐ[faceConformalMeasure side node ε] fun z ↦
        (Q.measuredJets d z).2.1 + G₀ (β z,Q.readValue d z) (Q.measuredJets d z).2.2 +
        Real.exp (δ * |z.1|) • Z₀ (β z,Q.readValue d z) := by
    have hs := ordinaryMeasured_equation_ae_scaled_finiteCoefficients
      W j.1 j.2 node ε hε hw hW hd
    filter_upwards [hs] with z hz
    rw [hG,hZ] at hz
    exact hz
  have hRead := Q.equation_centre_ae_zeroth_of_actual_measured_coefficients β G₀ Z₀ hEq
  exact Q.equation_centre_flatten_isometry_ae_indicator_of_measured
    (sphereProductForm_isSymplectic D).isNondegenerate (fibreDisc b) rfl _ hRead

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ordinaryMeasured_centre_flatten_ae_fixed_scaledZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinaryMeasured_centre_flatten_ae_fixed_scaledZ


end JainFirst.Unconditional.DiscNonlinear
