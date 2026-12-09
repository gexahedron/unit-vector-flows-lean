module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryScaledFibres
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryMeasuredFinite
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryMeasuredScaledDerivative
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryMeasuredScaledDomain
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredHadamard
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredRemainderFromCoefficients

/-! The ordinary part of the retained W satisfies the measured
two-state value remainder estimate in the original physical norms.
No uniform source embedding or source norm smallness is assumed. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis JainFirst.StripGluing
  OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 3000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Bkg" => (RoundGraphSpatialJetFeatures E × ℝ)

theorem RetainedJointOriginalDiscW.exists_ordinary_measured_value_remainder_bound
    (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ)
    (hDomains : W.PhysicalDomains) :
    ∃ (r C : ℝ), 0 < r ∧ r < W.radius ∧ 0 < C ∧
      ∀ (j : RetainedOrdinaryDiscTag P) (node ε : ℝ) (hε : 0<ε), ε ≤ 1 →
        let Q := W.ordinaryMeasured j.1 j.2 node ε hε
        ∀ u v : FaceConformalW1p j.2.2.1 node ε δ Q.native.chart.planes,
          u ∈ Q.region → v ∈ Q.region →
          (∀ z ∈ Floer.closedStrip, Q.readValue u z ∈ ball (0 : Fibre) r) →
          (∀ z ∈ Floer.closedStrip, Q.readValue v z ∈ ball (0 : Fibre) r) →
          ‖remainder Q.equation Q.derivative u - remainder Q.equation Q.derivative v‖ ≤
            C * ((‖Q.physicalValue u‖ + ‖Q.physicalValue v‖) * ‖u-v‖ +
              ‖Q.physicalValue (u-v)‖ * (‖u‖ + ‖v‖)) := by
  obtain ⟨r,L,hr,hrW,hL,hLip⟩ := W.exists_ordinary_actual_scaled_fibre_lipschitz hw
  refine ⟨r,2*L,hr,hrW,mul_pos (by norm_num) hL,?_⟩
  intro j node ε hε hε₁
  dsimp only
  intro u v hu hv huV hvV
  let s := j.1
  let c := j.2
  let side := c.2.1
  let Aₛ := retainedNativeDiscAxes G φ axes εL s
  let D := P.data s
  let m := ordinaryDiscFaceCore c.2.2 node hε
  let T := ((W.ordinary s).frames c).transport node ε hε
  let Q := W.ordinaryMeasured s c node ε hε
  let X := FaceConformalW1p side node ε δ Q.native.chart.planes
  let μ := faceConformalMeasure side node ε
  let J := faceConformalMeasuredJetReadback side node Q.scale_pos δ Q.native.chart.planes
  let R := Q.native.tube.fullBoundedValue.comp Q.sourceEquiv.symm.toContinuousLinearMap
  let bg (z : Point) : Bkg :=
    let p := mixedStageCompatibleCoreSpatialJetAt G Aₛ m T z
    let a := faceSourceFactor side node ε z
    ((p.1,(a • p.2.1,a • p.2.2)),a)
  let G₀ := nativeDiscScaledSpatialPrincipal G φ Aₛ m D.complexStructure
  let Z₀ := nativeDiscScaledSpatialZeroth G φ Aₛ m D.complexStructure
  obtain ⟨U,hU,hRange,_,hZ⟩ :=
    ordinaryMeasured_scaled_finite_coefficient_domain W s c node ε hε hDomains
  have hAC : μ ≪ ν := by
    change faceConformalMeasure side node ε ≪ ν
    rw [faceConformalMeasure_exact side node hε]
    exact withDensity_absolutelyContinuous _ _
  have hOpen : ∀ᵐ z ∂μ, z ∈ Floer.openStrip := Floer.openStrip_ae.filter_mono hAC.ae_le
  have hBg : ∀ᵐ z ∂μ, bg z ∈ U := by
    filter_upwards [hOpen] with z hz
    exact hRange (Ioo_subset_Icc_self hz)
  have hEq (d : X) (hd : d ∈ Q.region) :=
    Q.equation_ae_factored_actual_coefficients bg U hU hBg G₀ Z₀ hZ
      (fun _ hb ↦ ordinaryMeasured_equation_ae_scaled_finiteCoefficients
        W s c node ε hε hw hDomains hb) hd
  have hD (d : X) := ordinaryMeasured_derivative_ae_scaled_finiteCoefficients
    W s c node ε hε hw hDomains d
  have hLinear (d : X) : (Q.derivative d : Point → Fibre) =ᵐ[μ] fun z ↦
      (J d z).2.1 + G₀ (bg z,0) (J d z).2.2 +
        fiberHadamardFactor Z₀ (bg z,0) (J d z).1 := by
    filter_upwards [hD d] with z hz
    rw [fiberHadamardFactor_zero]
    exact hz
  have hNative : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0:Fibre) r, ∀ y ∈ ball (0:Fibre) r,
      ‖G₀ (bg z,x)-G₀ (bg z,y)‖ ≤ L*‖x-y‖ ∧
      ‖fiberHadamardFactor Z₀ (bg z,x)-fiberHadamardFactor Z₀ (bg z,y)‖ ≤ L*‖x-y‖ :=
    fun z hz x hx y hy ↦ hLip j node ε hε hε₁ z (Ioo_subset_Icc_self hz) x y hx hy
  have hMain := norm_measured_remainder_sub_le_of_actual_jets J R Q.equation Q.derivative
    (fun z w ↦ G₀ (bg z,w)) (fun z w ↦ fiberHadamardFactor Z₀ (bg z,w))
    Floer.openStrip hOpen hL.le Q.region hNative hEq hLinear u v hu hv
    (fun z hz ↦ huV z (Ioo_subset_Icc_self hz)) (fun z hz ↦ hvV z (Ioo_subset_Icc_self hz))
  have hNorm (d : X) : ‖R d‖ = ‖Q.physicalValue d‖ := by
    change ‖Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm d)‖ =
      ‖Q.native.tube.value (Q.sourceEquiv.symm d)‖
    exact Q.native.tube.norm_fullBoundedValue (Q.sourceEquiv.symm d)
  change ‖remainder Q.equation Q.derivative u - remainder Q.equation Q.derivative v‖ ≤
    2 * L * ((‖Q.physicalValue u‖ + ‖Q.physicalValue v‖) * ‖u-v‖ +
      ‖Q.physicalValue (u-v)‖ * (‖u‖ + ‖v‖))
  rw [← hNorm u,← hNorm v,← hNorm (u-v)]
  exact hMain

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_ordinary_measured_value_remainder_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointOriginalDiscW.exists_ordinary_measured_value_remainder_bound

end JainFirst.Unconditional.DiscNonlinear
