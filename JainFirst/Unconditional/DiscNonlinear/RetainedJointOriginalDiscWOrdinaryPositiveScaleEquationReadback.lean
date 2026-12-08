module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredHadamardFlatten
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryPositiveScaleCentreReadback
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryMeasuredScaledDomain

/-! Read the entire transported ordinary equation, not just its
centre and centre derivative. Use the literal ordinary W and its
fixed marked-disc midpoint. The source transport is supplied. -/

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
set_option maxHeartbeats 2600000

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
local notation "disc" => j.2.2.2
local notation "side" => j.2.2.1
local notation "o" => (stripTransportMidpoint,stripTransportMidpoint)
local notation "Aₓ" => retainedNativeDiscAxes G φ axes εL j.1
local notation "m₀" => ordinaryDiscFaceCore disc 0 (one_pos : (0:ℝ)<1)

/-- For any supplied source transport whose state belongs to the
actual Q region, the flattened nonlinear operator has the encoded
native jets, the original fixed physical coefficients (with their
usual Hadamard factor), and the true compactly supported offset. -/
theorem ordinaryMeasured_equation_flatten_ae_fixed_factored
    (hw : StageWeight G φ P δ) (hW : W.PhysicalDomains)
    {X₀ : Type} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    {ε : ℝ} (hε : 0 < ε) :
    let Q := W.ordinaryMeasured j.1 j.2 node ε hε
    let β := ordinaryActualScaledBackground W j node ε hε
    ∀ (g : X₀ ≃L[ℝ] FaceConformalW1p side node ε δ Q.native.chart.planes)
      (u : X₀), g u ∈ Q.region →
      ((faceConformalLpIsometry side node hε (Q.equation (g u)) :
        StripLp (E := Fibre) 4) : Point → Fibre) =ᵐ[ν] fun z ↦
        (discCentreInsertionSupport side node).indicator (fun p ↦
          (faceSqrtFactor side node ε p)⁻¹ • (Real.exp (δ * |p.1|) •
            ordinaryFixedPhysicalZeroth j (β p,0))) z +
        ((g u).val z).2.1 +
        ordinaryFixedPhysicalPrincipal j (β z,Q.readValue (g u) z) ((g u).val z).2.2 +
        fiberHadamardFactor (ordinaryFixedPhysicalZeroth j)
          (β z,Q.readValue (g u) z) ((g u).val z).1 := by
  dsimp only
  intro g u hu
  let Q := W.ordinaryMeasured j.1 j.2 node ε hε
  let m := ordinaryDiscFaceCore disc node hε
  let β := ordinaryActualScaledBackground W j node ε hε
  let G₀ := ordinaryFixedPhysicalPrincipal j
  let Z₀ := ordinaryFixedPhysicalZeroth j
  let X := FaceConformalW1p side node ε δ Q.native.chart.planes
  have hH := retainedNativeDiscAxes_hamiltonian hw j.2.1
  have hm : m.straightened Aₓ o = (m₀).straightened Aₓ o :=
    (ordinaryDiscFace_straightened_transport_midpoint disc hH node hε).trans
      (ordinaryDiscFace_straightened_transport_midpoint disc hH 0 one_pos).symm
  obtain ⟨hG,hZ⟩ := nativeDiscScaledSpatialCoefficients_eq_of_midpoint
    G φ Aₓ m m₀ (P.data j.1).complexStructure hm
  obtain ⟨U,hU,hRange,_,hSmoothZ⟩ :=
    ordinaryMeasured_scaled_finite_coefficient_domain W j.1 j.2 node ε hε hW
  rw [hZ] at hSmoothZ
  have hAC : faceConformalMeasure side node ε ≪ ν := withDensity_absolutelyContinuous _ _
  have hOpen : ∀ᵐ z ∂faceConformalMeasure side node ε, z ∈ Floer.openStrip :=
    Floer.openStrip_ae.filter_mono hAC.ae_le
  have hBg : ∀ᵐ z ∂faceConformalMeasure side node ε, β z ∈ U := by
    filter_upwards [hOpen] with z hz
    exact hRange (Ioo_subset_Icc_self hz)
  have hEq (d : X) (hd : d ∈ Q.region) :
      (Q.equation d : Point → Fibre) =ᵐ[faceConformalMeasure side node ε] fun z ↦
        (Q.measuredJets d z).2.1 + G₀ (β z,Q.readValue d z) (Q.measuredJets d z).2.2 +
        Real.exp (δ * |z.1|) • Z₀ (β z,Q.readValue d z) := by
    have hs := ordinaryMeasured_equation_ae_scaled_finiteCoefficients
      W j.1 j.2 node ε hε hw hW hd
    filter_upwards [hs] with z hz
    rw [hG,hZ] at hz
    exact hz
  have hFact := Q.equation_ae_flattened_factored_actual_coefficients
    β U hU hBg G₀ Z₀ hSmoothZ hEq hu
  have hO := ordinaryMeasured_centre_flatten_ae_fixed_scaledZ W j node hw hW hε
  filter_upwards [hFact,hO] with z hf ho
  rw [hf,ho]

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ordinaryMeasured_equation_flatten_ae_fixed_factored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinaryMeasured_equation_flatten_ae_fixed_factored

end JainFirst.Unconditional.DiscNonlinear
