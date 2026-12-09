module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryCoefficientContext
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscScaledOrdinaryCoefficientAlgebra
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredEquation

/-! The original ordinary face's measured residual is a smooth finite
coefficient expression on the same W. Both measured derivative slots
and the Hamiltonian force are in the actual conformally scaled frame. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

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
local notation "D₀" => P.data s
local notation "m" => ordinaryDiscFaceCore c.2.2 node hε
local notation "T" => ((W.ordinary s).frames c).transport node ε hε
local notation "Qₓ" => W.ordinaryMeasured s c node ε hε
local notation "a" => faceSourceFactor c.2.1 node ε
local notation "μa" => faceConformalMeasure c.2.1 node ε
local notation "X" => FaceConformalW1p c.2.1 node ε δ (Qₓ).native.chart.planes

/-- Exact original measured ordinary equation on its entire regional
source, with the literal finite source frame built into W. -/
theorem ordinaryMeasured_equation_ae_scaled_finiteCoefficients
    (hw : StageWeight G φ P δ) (hDomains : W.PhysicalDomains)
    {b : X} (hb : b ∈ (Qₓ).region) :
    ((Qₓ).equation b : Point → Fibre) =ᵐ[μa] fun z ↦
      let j : RoundGraphSpatialJetFeatures E := mixedStageCompatibleCoreSpatialJetAt G Aₓ m T z
      let Z : RoundGraphSpatialJetFeatures E × ℝ := ((j.1,(a z • j.2.1,a z • j.2.2)),a z)
      (((Qₓ).measuredJets b) z).2.1 +
        nativeDiscScaledSpatialPrincipal G φ Aₓ m (D₀).complexStructure
          (Z,(Qₓ).readValue b z)
          (((Qₓ).measuredJets b) z).2.2 +
        Real.exp (δ * |z.1|) • nativeDiscScaledSpatialZeroth G φ Aₓ m (D₀).complexStructure
          (Z,(Qₓ).readValue b z) := by
  let Q := Qₓ
  obtain ⟨bg,_,_,_,_,_,hJet,hCoe⟩ :=
    ordinaryMeasured_native_coefficient_context W s c node ε hε hw hDomains
  have hAC : μa ≪ μ := by
    rw [faceConformalMeasure_exact c.2.1 node hε]
    exact withDensity_absolutelyContinuous _ _
  have hChart : Q.sourceEquiv.symm b ∈ Q.native.chart.region := hb
  have hReg : Q.sourceEquiv.symm b ∈ Q.native.tube.region := by
    rw [Q.native.region_eq]
    exact hChart
  filter_upwards [Q.equation_ae_actual_scaled_slots hb, Floer.openStrip_ae.filter_mono hAC.ae_le]
    with z hz hzOpen
  let v : Fibre := Q.readValue b z
  have hv : v ∈ ball (0 : Fibre) Q.native.tube.radius := by
    change Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm b) z ∈ _
    rw [Q.native.tube.fullBoundedValue_apply]
    exact Q.native.tube.value_ball hReg _
  have hRead := hCoe z hzOpen v hv
  rw [hJet z (Ioo_subset_Icc_self hzOpen)] at hRead
  let j : RoundGraphSpatialJetFeatures E := mixedStageCompatibleCoreSpatialJetAt G Aₓ m T z
  let Z : RoundGraphSpatialJetFeatures E × ℝ := ((j.1,(a z • j.2.1,a z • j.2.2)),a z)
  have hp : nativeDiscScaledSpatialPrincipal G φ Aₓ m (D₀).complexStructure
      (Z,v) =
        Q.native.tube.pairPrincipalInFrame D₀ z v :=
    (nativeDiscScaledSpatialPrincipal_eq G φ Aₓ m (D₀).complexStructure (a z) j v).trans hRead.1
  have hz' : nativeDiscScaledSpatialZeroth G φ Aₓ m (D₀).complexStructure
      (Z,v) =
        a z • Q.native.tube.pairZerothResidualInFrame D₀ z v :=
    (nativeDiscScaledSpatialZeroth_eq G φ Aₓ m (D₀).complexStructure (a z) j v).trans
      (congrArg (fun w : Fibre ↦ a z • w) hRead.2)
  change (Q.equation b : Point → Fibre) z =
    ((Q.measuredJets b) z).2.1 +
      nativeDiscScaledSpatialPrincipal G φ Aₓ m (D₀).complexStructure (Z,v)
        ((Q.measuredJets b) z).2.2 +
      Real.exp (δ * |z.1|) • nativeDiscScaledSpatialZeroth G φ Aₓ m (D₀).complexStructure (Z,v)
  rw [hz,hp,hz',smul_comm (a z) (Real.exp (δ*|z.1|))]

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ordinaryMeasured_equation_ae_scaled_finiteCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinaryMeasured_equation_ae_scaled_finiteCoefficients

end JainFirst.Unconditional.DiscNonlinear
