module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceScaledCoefficients
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceIdentification
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredEquation

/-! Exact finite coefficient readback of the original completed local-S
equation in conformal coordinates. Both derivative slots and the
Hamiltonian use the physical scale factor. The supplied original tube
and the measured completed section are never reselected. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open Floer Floer.V4 NativeInterface.V2 Pairwise.TrineAmbient

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "E₃" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)

private theorem literal_tube_pair_eq
    {δ : ℝ} {p q : Bool → ℝ → Submodule ℝ E₃}
    (L : SpatialStripTube I₃ (M := TrineProduct) δ p)
    (R : SpatialStripTube I₃ (M := TrineProduct) δ q)
    (hp : p = q) (hLR : HEq L R) (D : StripData trineProductForm)
    (z : Point) (v : E₃) :
    L.radius = R.radius ∧ L.compactTube = R.compactTube ∧
      L.pairPrincipalInFrame D z v = R.pairPrincipalInFrame D z v ∧
      L.pairZerothResidualInFrame D z v = R.pairZerothResidualInFrame D z v := by
  subst q
  rw [eq_of_heq hLR]
  exact ⟨rfl,rfl,rfl,rfl⟩

variable {D : StripData trineProductForm} {x : HamiltonianChord D globalTrine globalEquators}
  {f : C(Sq,TrineProduct)}
  {δ : ℝ} {side : Bool} {node ε : ℝ}
  {hEdge : ∀ s x, f (trineSpatialEdge s x) ∈ (trineArcBrane s).support}

local notation "a" => faceSourceFactor side node ε
local notation "μa" => faceConformalMeasure side node ε

/-- The actual source frame multiplies both horizontal feature slots by a.
The centre feature itself is unchanged. -/
def scaled_trine_native_feature (T : StripProductTransport (trineSpatialIndexedMap f))
    (side : Bool) (node ε : ℝ) (z : Point) : ℝ × TrineSpatialJetFeatures :=
  let k := faceSourceFactor side node ε z
  let j := trineSpatialResidualJetAt f T z
  (k,(j.1,(k • j.2.1,k • j.2.2)))

variable (Q : ConformalRetainedDiscSection D x (trineArcBrane false) (trineArcBrane true) f δ side node ε)
local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes

/-- The literal scaled finite coefficients express the actual measured
equation on the entire completed original local-S region. Its pointwise
value and both measured derivative slots come from the same Q. -/
theorem trine_measured_equation_ae_scaled_finite_coefficients
    (T : StripProductTransport (trineSpatialIndexedMap f))
    (S : SpatialStripTube I₃ (M := TrineProduct) δ (trineSpatialPlanes f T hEdge))
    (hP : Q.native.chart.planes = trineSpatialPlanes f T hEdge)
    (hSame : HEq Q.native.tube S)
    (hTube : Q.native.tube.compactTube = trineSpatialCompactTube f T)
    (hf : ContMDiffOn 𝓘(ℝ,Point) I₃ ∞ (stripMap f) closedStrip)
    (U : Set TrineSpatialFeatures) (hU : range (trineSpatialFeatures f T) ⊆ U)
    (hDom : U ×ˢ ball (0:E₃) S.radius ⊆ trineSpatialResidualDomain f)
    {b : X} (hb : b ∈ Q.region) :
    (Q.equation b : Point → E₃) =ᵐ[μa] fun z ↦
      ((Q.measuredJets b) z).2.1 +
        scaledTrineFacePrincipal f D
          (scaled_trine_native_feature T side node ε z,Q.readValue b z)
          ((Q.measuredJets b) z).2.2 +
        Real.exp (δ * |z.1|) • scaledTrineFaceZeroth f D
          (scaled_trine_native_feature T side node ε z,Q.readValue b z) := by
  have hAC : μa ≪ μ := by
    rw [faceConformalMeasure_exact side node Q.scale_pos]
    exact withDensity_absolutelyContinuous _ _
  have hChart : Q.sourceEquiv.symm b ∈ Q.native.chart.region := hb
  have hReg : Q.sourceEquiv.symm b ∈ Q.native.tube.region := by
    rw [Q.native.region_eq]
    exact hChart
  filter_upwards [Q.equation_ae_actual_scaled_slots hb, Floer.openStrip_ae.filter_mono hAC.ae_le]
    with z hz hzOpen
  let v : E₃ := Q.readValue b z
  have hvQ : v ∈ ball (0:E₃) Q.native.tube.radius := by
    change Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm b) z ∈ _
    rw [Q.native.tube.fullBoundedValue_apply]
    exact Q.native.tube.value_ball hReg _
  obtain ⟨hR,hK,hQP,hQZ⟩ := literal_tube_pair_eq Q.native.tube S hP hSame D z v
  have hTubeS : S.compactTube = trineSpatialCompactTube f T := hK.symm.trans hTube
  have hv : v ∈ ball (0:E₃) S.radius := hR ▸ hvQ
  have hD : (trineSpatialResidualFeatureMap f T z,v) ∈ trineSpatialResidualDomain f :=
    hDom ⟨hU (mem_range_self (stripParameter z.1,chordParameter z.2)),hv⟩
  have hP' := completedTrineFaceResidualPrincipal_eq_pair (D := D) f T S hTubeS z
    (Ioo_subset_Icc_self hzOpen) v hv hD
  have hZ' := completedTrineFaceResidualZeroth_eq_pair (D := D) f T S hTubeS hf z hzOpen v hv hD
  let j := trineSpatialResidualJetAt f T z
  have hp : scaledTrineFacePrincipal f D (scaled_trine_native_feature T side node ε z,v) =
      Q.native.tube.pairPrincipalInFrame D z v :=
    (scaledTrineFacePrincipal_exact f D (a z) j.1 j.2.1 j.2.2 v).trans
      (hP'.trans hQP.symm)
  have hz' : scaledTrineFaceZeroth f D (scaled_trine_native_feature T side node ε z,v) =
      a z • Q.native.tube.pairZerothResidualInFrame D z v :=
    (scaledTrineFaceZeroth_exact f D (a z) j.1 j.2.1 j.2.2 v).trans
      (congrArg (fun w : E₃ ↦ a z • w) (hZ'.trans hQZ.symm))
  change (Q.equation b : Point → E₃) z = _
  rw [hz,hp,hz',smul_comm (a z) (Real.exp (δ*|z.1|))]

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.trine_measured_equation_ae_scaled_finite_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.trine_measured_equation_ae_scaled_finite_coefficients
