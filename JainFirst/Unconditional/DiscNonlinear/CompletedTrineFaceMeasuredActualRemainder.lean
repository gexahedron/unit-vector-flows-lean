module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceMeasuredScaledFiniteDerivative
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredHadamard
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredRemainderFromCoefficients
import all JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceMeasuredScaledFiniteEquation

/-! The scaled coefficients control the original local-S measured
remainder on the same selected Q for all regional states in the
physical fibre ball, with the exact continuous values. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open Floer Floer.V4 NativeDiscFacePreglue NativeInterface.V2 Pairwise.TrineAmbient
open JainFirst.Analysis JainFirst.StripGluing

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "E₃" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Bkg" => (ℝ × TrineSpatialJetFeatures)
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)
local instance : ProperSpace E₃ := FiniteDimensional.proper ℝ E₃
local instance : ProperSpace Bkg := FiniteDimensional.proper ℝ Bkg

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {a : HilbertParameters}
  {x : HamiltonianChord (F.data a) globalTrine globalEquators} {side : Bool}
  {maslov : DiscClass (sideBrane globalTrine globalEquators side) → ℤ} {δ : ℝ}

/-- Completed measured local-S remainder at the exact original retained
row. The two input states are regional and their actual values stay in
the fibre ball; there is no smallness assumption in the source norm. -/
theorem trine_measured_value_remainder_sub_le_of_actual_scaled_bounds
    (hεL : 0 < εL) (hπ : εL < Real.pi) (b : Fibre F a x side maslov)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (T : StripProductTransport (trineSpatialIndexedMap (preglue b node hε)))
    (Q : ConformalRetainedDiscSection (F.data a) x (trineArcBrane false)
      (trineArcBrane true) (preglue b node hε) δ side node ε)
    (S : SpatialStripTube I₃ (M := TrineProduct) δ
      (trineSpatialPlanes (preglue b node hε) T (preglue_edges b node hε)))
    (hP : Q.native.chart.planes = trineSpatialPlanes (preglue b node hε) T (preglue_edges b node hε))
    (hSame : HEq Q.native.tube S)
    (hTube : Q.native.tube.compactTube = trineSpatialCompactTube (preglue b node hε) T)
    (U₀ : Set TrineSpatialFeatures) (hU₀ : IsOpen U₀)
    (hRange : range (trineSpatialFeatures (preglue b node hε) T) ⊆ U₀)
    (hDom : U₀ ×ˢ ball (0:E₃) S.radius ⊆ trineSpatialResidualDomain (preglue b node hε))
    {r L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ z ∈ openStrip, ∀ u ∈ ball (0 : E₃) r, ∀ v ∈ ball (0 : E₃) r,
      ‖scaledTrineFacePrincipal (preglue b node hε) (F.data a)
          (scaled_trine_native_feature T side node ε z,u) -
        scaledTrineFacePrincipal (preglue b node hε) (F.data a)
          (scaled_trine_native_feature T side node ε z,v)‖ ≤ L*‖u-v‖ ∧
      ‖fiberHadamardFactor (scaledTrineFaceZeroth (preglue b node hε) (F.data a))
          (scaled_trine_native_feature T side node ε z,u) -
        fiberHadamardFactor (scaledTrineFaceZeroth (preglue b node hε) (F.data a))
          (scaled_trine_native_feature T side node ε z,v)‖ ≤ L*‖u-v‖)
    (u v : FaceConformalW1p side node ε δ Q.native.chart.planes)
    (hu : u ∈ Q.region) (hv : v ∈ Q.region)
    (huV : ∀ z ∈ closedStrip, Q.readValue u z ∈ ball (0 : E₃) r)
    (hvV : ∀ z ∈ closedStrip, Q.readValue v z ∈ ball (0 : E₃) r) :
    ‖remainder Q.equation Q.derivative u - remainder Q.equation Q.derivative v‖ ≤
      2 * L * ((‖Q.physicalValue u‖ + ‖Q.physicalValue v‖) * ‖u-v‖ +
        ‖Q.physicalValue (u-v)‖ * (‖u‖ + ‖v‖)) := by
  let f := preglue b node hε
  let X := FaceConformalW1p side node ε δ Q.native.chart.planes
  let μ := faceConformalMeasure side node ε
  let J := faceConformalMeasuredJetReadback side node Q.scale_pos δ Q.native.chart.planes
  let R := Q.native.tube.fullBoundedValue.comp Q.sourceEquiv.symm.toContinuousLinearMap
  let bg := scaled_trine_native_feature T side node ε
  let G := scaledTrineFacePrincipal f (F.data a)
  let Z := scaledTrineFaceZeroth f (F.data a)
  let U : Set Bkg := (fun q ↦ q.2.1) ⁻¹' U₀
  have hU : IsOpen U := hU₀.preimage (continuous_fst.comp continuous_snd)
  have hA : faceConformalMeasure side node ε ≪ ν := withDensity_absolutelyContinuous _ _
  have hOpen : ∀ᵐ z ∂μ, z ∈ openStrip := openStrip_ae.filter_mono hA.ae_le
  have hBg : ∀ᵐ z ∂μ, bg z ∈ U := Eventually.of_forall fun z ↦ by
    change trineSpatialFeatures f T (stripParameter z.1,chordParameter z.2) ∈ U₀
    exact hRange (mem_range_self (stripParameter z.1,chordParameter z.2))
  have hR : Q.native.tube.radius = S.radius := (literal_tube_pair_eq
    Q.native.tube S hP hSame (F.data a) (0,0) 0).1
  have hSub : U ×ˢ ball (0:E₃) Q.native.tube.radius ⊆ scaledTrineFaceFeatureDomain f := by
    intro p hp
    change (p.1.2.1,p.2) ∈ trineSpatialResidualDomain f
    have hvS : p.2 ∈ ball (0:E₃) S.radius := by
      rw [← hR]
      exact hp.2
    exact hDom ⟨hp.1,hvS⟩
  have hZ := (contDiffOn_scaledTrineFaceZeroth f (F.data a)).mono hSub
  have hEq (d : X) (hd : d ∈ Q.region) :=
    Q.equation_ae_factored_actual_coefficients bg U hU hBg G Z hZ
      (fun b' hb ↦ trine_measured_equation_ae_scaled_finite_coefficients Q T S hP hSame hTube
        (preglue_smooth b node hε) U₀ hRange hDom hb) hd
  have hD (d : X) := trine_measured_derivative_ae_scaled_finite_coefficients
    hεL hπ b node hε T Q S hP hSame hTube U₀ hU₀ hRange hDom d
  have hLinear (d : X) : (Q.derivative d : Point → E₃) =ᵐ[μ] fun z ↦
      (J d z).2.1 + G (bg z,0) (J d z).2.2 + fiberHadamardFactor Z (bg z,0) (J d z).1 := by
    filter_upwards [hD d] with z hz
    rw [fiberHadamardFactor_zero]
    exact hz
  have hMain := norm_measured_remainder_sub_le_of_actual_jets J R Q.equation Q.derivative
    (fun z v ↦ G (bg z,v)) (fun z v ↦ fiberHadamardFactor Z (bg z,v))
    openStrip hOpen hL Q.region hLip hEq hLinear u v hu hv
    (fun z hz ↦ huV z (Ioo_subset_Icc_self hz)) (fun z hz ↦ hvV z (Ioo_subset_Icc_self hz))
  have hNorm (d : X) : ‖R d‖ = ‖Q.physicalValue d‖ := by
    change ‖Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm d)‖ =
      ‖Q.native.tube.value (Q.sourceEquiv.symm d)‖
    exact Q.native.tube.norm_fullBoundedValue (Q.sourceEquiv.symm d)
  simpa only [hNorm] using hMain

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.trine_measured_value_remainder_sub_le_of_actual_scaled_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.trine_measured_value_remainder_sub_le_of_actual_scaled_bounds
