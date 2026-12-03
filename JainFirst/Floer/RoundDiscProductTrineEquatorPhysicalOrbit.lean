module

public import JainFirst.Floer.RoundDiscProductTrineEquatorFrameGeometry
public import JainFirst.Floer.RoundDiscProductTrineEquatorOrbit
public import JainFirst.Floer.RoundTrineDiscPhysicalOrbit
import all JainFirst.Floer.RoundDiscProductTrineEquatorFrameGeometry
import all JainFirst.Floer.RoundDiscProductTrineEquatorOrbit
import all JainFirst.Floer.RoundTrineDiscPhysicalOrbit
import all JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.RoundDiscProductRawCoordinates
import all JainFirst.Floer.RoundDiscProductTrineEquatorSection
import all JainFirst.Native.CompactDiscTrineSlice
import all JainFirst.Floer.MinimalDiscSimplicity

/-! Read the two actual source-automorphism directions in the product's
reference physical frame and its original compact raw completion. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 140000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "V₁" => RoundTrineAmbientModel
local notation "V₂" => EuclideanSpace ℝ (Fin 2)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "Iₚ" => triangleModel.prod (𝓡 2)
local notation "coord(" i ")" => roundDiscProductDomainEquiv (p := (q : ℝ≥0∞))
  (roundTrineAmbientPlanes i) roundDiscEquatorNativePlanes
local notation "mapₚ(" hq "," d "," a ")" => roundDiscProductMap (RoundTrineDiscOffShellChart.map d) (roundDiscEquatorNativeMap hq a)
local notation "frameₚ" => roundTrineEquatorNativeFrame

private theorem raw_moving_orbit (hq : 2 < q) (i : Fin 3) (j : Fin 2) :
    let x := roundTrineEquatorNativeOrbit hq i j
    let ξ := roundTrineAmbientLinear.symm ∘ compactTrineSourceField (triangleFactorRotation i) j
    (x.val : ℂ → (V₁ × V₂) × (V₁ × V₂) × (V₁ × V₂)) =ᵐ[μ] jet (fun z ↦ (ξ z, 0)) := by
  dsimp only
  let E := coord(i)
  let x := roundTrineEquatorNativeOrbit hq i j
  let x₁ := roundTrineDiscAmbientOrbit hq i j
  let ξ := roundTrineAmbientLinear.symm ∘ compactTrineSourceField (triangleFactorRotation i) j
  let η : ℂ → V₂ := fun _ ↦ 0
  have hξ : ContDiffOn ℝ ∞ ξ closedDisc := roundTrineAmbientLinear.symm.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiff_compactTrineSourceField (triangleFactorRotation i) j).contDiffOn
  have hx : E x = (x₁, 0) := E.apply_symm_apply _
  let v := (x₁.val, (0 : Lp (V₂ × V₂ × V₂) q μ))
  have hv : v = roundDiscProductRawEquiv x.val := by
    have H := roundDiscProductDomainEquiv_val (roundTrineAmbientPlanes i) roundDiscEquatorNativePlanes x
    change ((E x).1.val, (E x).2.val) = _ at H
    rw [hx] at H
    exact H
  have hW : x.val = roundDiscProductRawEquiv.symm v := by rw [hv, ContinuousLinearEquiv.symm_apply_apply]
  change (x.val : ℂ → (V₁ × V₂) × (V₁ × V₂) × (V₁ × V₂)) =ᵐ[μ] jet (fun z ↦ (ξ z, η z))
  rw [hW]
  change roundDiscProductRawJoinL v =ᵐ[μ] jet (fun z ↦ (ξ z, η z))
  have hz : ∀ᵐ z ∂μ, z ∈ closedDisc := by
    unfold surfaceMeasure
    exact (ae_restrict_mem isOpen_ball.measurableSet).mono fun _ hz ↦ ball_subset_closedBall hz
  have hzero : (⇑(0 : Lp (V₂ × V₂ × V₂) q μ)) =ᵐ[μ] 0 := Lp.coeFn_zero (V₂ × V₂ × V₂) (q : ℝ≥0∞) μ
  filter_upwards [roundDiscProductRawJoinL_ae v, roundTrineDiscAmbientOrbit_raw hq i j,
    hzero, hz] with z h hleft hright hclosed
  have hη : v.2 z = jet η z := by
    change (0 : Lp (V₂ × V₂ × V₂) q μ) z = _
    rw [hright]
    simp [surfaceJet, compactDiscNorm, η]
    rfl
  rw [h, show v.1 z = jet ξ z from hleft, hη,
    ← roundDiscProductJet ξ η hξ contDiffOn_const z hclosed, roundDiscProductSlotEquiv.symm_apply_apply]

/-- The actual native product source vectors are literal raw jets of the
physical conformal directions fixing the first source mark. -/
theorem roundTrineEquatorNativeOrbit_raw_physical (hq : 2 < q) (i : Fin 3) {g : TriangleRotationGroup}
    (d : RoundTrineDiscOffShellChart hq i g) (a : Circle) (j : Fin 2) :
    let u := mapₚ(hq,d,a) 0
    ((roundTrineEquatorNativeOrbit hq i j).val : ℂ → (V₁ × V₂) × (V₁ × V₂) × (V₁ × V₂)) =ᵐ[μ]
      jet (fun z ↦ frameₚ hq i d a 0 z (mfderivWithin Iℂ Iₚ u closedDisc z
        ((tangentSpaceCastModel Iℂ z).symm (roundTrineMarkedOrbitSource j z)))) := by
  let E := coord(i)
  let u := mapₚ(hq,d,a) 0
  let p := (roundDiscSphereEquatorPoint a).val
  let ξ₁ := roundTrineAmbientLinear.symm ∘ compactTrineSourceField (triangleFactorRotation i) j
  let ξ : ℂ → V₁ × V₂ := fun z ↦ (ξ₁ z, 0)
  let v (z : ℂ) := frameₚ hq i d a 0 z (mfderivWithin Iℂ Iₚ u closedDisc z
    ((tangentSpaceCastModel Iℂ z).symm (roundTrineMarkedOrbitSource j z)))
  change ((roundTrineEquatorNativeOrbit hq i j).val : ℂ → (V₁ × V₂) × (V₁ × V₂) × (V₁ × V₂)) =ᵐ[μ] jet v
  have hu : u = fun z ↦ (d.map 0 z, p) := by
    funext z
    change (d.map (E 0).1 z, roundDiscEquatorNativeMap hq a (E 0).2 z) = _
    rw [E.map_zero]
    change (d.map 0 z, roundDiscEquatorNativeMap hq a 0 z) = _
    rw [roundDiscEquatorNativeMap_zero]
  have hm := d.core_smooth 0 d.zero_core
  have hEq : EqOn ξ v closedDisc := by
    intro z hz
    let w := (tangentSpaceCastModel Iℂ z).symm (roundTrineMarkedOrbitSource j z)
    have hD : mfderivWithin Iℂ Iₚ u closedDisc z w =
        (mfderivWithin Iℂ triangleModel (d.map 0) closedDisc z w, 0) := by
      rw [hu, mfderivWithin_prodMk ((hm.mdifferentiableOn (by simp)) z hz)
        mdifferentiableWithinAt_const (uniqueMDiffOn_closedDisc z hz)]
      rw [mfderivWithin_const]
      rfl
    change ξ z = frameₚ hq i d a 0 z (mfderivWithin Iℂ Iₚ u closedDisc z w)
    rw [prod_frame_apply]
    change ξ z = (d.frame (E 0).1 z (mfderivWithin Iℂ Iₚ u closedDisc z w).1,
      roundDiscEquatorNativeFrame hq a (E 0).2 z (mfderivWithin Iℂ Iₚ u closedDisc z w).2)
    rw [hD, E.map_zero]
    refine Prod.ext ?_ (map_zero _).symm
    change ξ₁ z = d.frame 0 z (mfderivWithin Iℂ triangleModel (d.map 0) closedDisc z w)
    apply roundTrineAmbientLinear.injective
    change roundTrineAmbientLinear (roundTrineAmbientLinear.symm
        (compactTrineSourceField (triangleFactorRotation i) j z)) = _
    rw [roundTrineAmbientLinear.apply_symm_apply, d.frame_reference z hz,
      roundTrineReference_withinDerivative i g (d.map 0) hm (fun z ↦ congrFun d.map_zero z) z hz]
    fin_cases j
    · exact compactTrineSourceField_zero (triangleFactorRotation i) z
    · exact compactTrineSourceField_one (triangleFactorRotation i) z
  have hz : ∀ᵐ z ∂μ, z ∈ closedDisc := by
    unfold surfaceMeasure
    exact (ae_restrict_mem isOpen_ball.measurableSet).mono fun _ hz ↦ ball_subset_closedBall hz
  filter_upwards [raw_moving_orbit hq i j, hz] with z h hz
  rw [h]
  change jet ξ z = jet v z
  simp only [surfaceJet, hEq hz, fderivWithin_congr' (𝕜 := ℝ) hEq hz]

end JainFirst.NativeInterface.V2
