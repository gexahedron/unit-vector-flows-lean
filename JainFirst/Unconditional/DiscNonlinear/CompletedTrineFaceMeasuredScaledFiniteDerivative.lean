module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredActualCentreDerivative
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceMeasuredScaledFiniteEquation
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceSuppliedCoefficientsRawJet
import all JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceMeasuredScaledFiniteEquation
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! The measured linearization of the actual recovered trine local-S
section uses the displaced nonlinear coefficients at zero and the
vertical derivative of the true conformally scaled zeroth coefficient. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open Floer Floer.V4 NativeDiscFacePreglue NativeInterface.V2 Pairwise.TrineAmbient JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "E₃" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => TrineSpatialJetFeatures
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)

local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace E₃ := FiniteDimensional.proper ℝ E₃

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {a : HilbertParameters}
  {x : HamiltonianChord (F.data a) globalTrine globalEquators} {side : Bool}
  {maslov : DiscClass (sideBrane globalTrine globalEquators side) → ℤ} {δ : ℝ}

theorem trine_measured_derivative_ae_scaled_finite_coefficients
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
    (d : FaceConformalW1p side node ε δ Q.native.chart.planes) :
    (Q.derivative d : Point → E₃) =ᵐ[faceConformalMeasure side node ε] fun z ↦
      ((Q.measuredJets d) z).2.1 +
        scaledTrineFacePrincipal (preglue b node hε) (F.data a)
          (scaled_trine_native_feature T side node ε z,0) ((Q.measuredJets d) z).2.2 +
        fderiv ℝ (fun v : E₃ ↦ scaledTrineFaceZeroth (preglue b node hε) (F.data a)
          (scaled_trine_native_feature T side node ε z,v)) 0 ((Q.measuredJets d) z).1 := by
  let f := preglue b node hε
  let D := F.data a
  let G := trineSpatialResidualPrincipal f D
  let Z := trineSpatialResidualZeroth f D
  let U : Set Jets := Prod.fst ⁻¹' U₀
  have hU : IsOpen U := hU₀.preimage continuous_fst
  obtain ⟨hR,hK,_,_⟩ := literal_tube_pair_eq Q.native.tube S hP hSame D (0,0) 0
  have hTubeS : S.compactTube = trineSpatialCompactTube f T := hK.symm.trans hTube
  obtain ⟨bg,hJet,hB,hGS,hZS,hCoeS⟩ :=
    exists_trine_supplied_face_coefficients_with_raw_jet b node hε hεL hπ T S hTubeS U₀ hRange hDom
  have hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0:E₃) Q.native.tube.radius) := by
    rw [hR]
    exact hGS
  have hZ : ContDiffOn ℝ ∞ Z (U ×ˢ ball (0:E₃) Q.native.tube.radius) := by
    rw [hR]
    exact hZS
  have hCoe (z : Point) (hz : z ∈ openStrip) (v : E₃) (hv : v ∈ ball 0 Q.native.tube.radius) :
      G (bg z,v) = Q.native.tube.pairPrincipalInFrame D z v ∧
        Z (bg z,v) = Q.native.tube.pairZerothResidualInFrame D z v := by
    have hvS : v ∈ ball 0 S.radius := by
      rw [← hR]
      exact hv
    obtain ⟨hGp,hZp⟩ := hCoeS z hz v hvS
    obtain ⟨_,_,hGQ,hZQ⟩ := literal_tube_pair_eq Q.native.tube S hP hSame D z v
    exact ⟨hGp.trans hGQ.symm,hZp.trans hZQ.symm⟩
  have hAC : faceConformalMeasure side node ε ≪ ν := withDensity_absolutelyContinuous _ _
  filter_upwards [Q.derivative_ae_actual_scaled_slots bg U hU G Z hG hZ hB hCoe d,
    Floer.openStrip_ae.filter_mono hAC.ae_le] with z hz hzOpen
  let w := faceSourceFactor side node ε z
  let j := trineSpatialResidualJetAt f T z
  have hj : bg z = j := hJet z (Ioo_subset_Icc_self hzOpen)
  have hGe : scaledTrineFacePrincipal f D (scaled_trine_native_feature T side node ε z,0) =
      G (bg z,0) := by
    rw [hj]
    exact scaledTrineFacePrincipal_exact f D w j.1 j.2.1 j.2.2 0
  let Zj (v : E₃) := Z (j,v)
  have hScaled : (fun v : E₃ ↦ scaledTrineFaceZeroth f D
      (scaled_trine_native_feature T side node ε z,v)) = w • Zj :=
    funext (scaledTrineFaceZeroth_exact f D w j.1 j.2.1 j.2.2)
  have hDe : fderiv ℝ (fun v : E₃ ↦ scaledTrineFaceZeroth f D
      (scaled_trine_native_feature T side node ε z,v)) 0 =
    w • fderiv ℝ (fun v : E₃ ↦ Z (j,v)) 0 :=
    (congrArg (fun B : E₃ → E₃ ↦ fderiv ℝ B 0) hScaled).trans
      (congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := Zj) w) (0:E₃))
  change (Q.derivative d : Point → E₃) z =
    ((Q.measuredJets d) z).2.1 +
      scaledTrineFacePrincipal f D (scaled_trine_native_feature T side node ε z,0)
        ((Q.measuredJets d) z).2.2 +
      fderiv ℝ (fun v : E₃ ↦ scaledTrineFaceZeroth f D
        (scaled_trine_native_feature T side node ε z,v)) 0 ((Q.measuredJets d) z).1
  rw [hGe,hDe,smul_apply,hj]
  simpa only [hj] using hz

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.trine_measured_derivative_ae_scaled_finite_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.trine_measured_derivative_ae_scaled_finite_coefficients
