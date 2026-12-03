module

public import JainFirst.Floer.RoundDiscProductClasswiseAcceptance
public import JainFirst.Floer.RoundDiscProductTrineEquatorAcceptanceGeometry
public import JainFirst.Floer.RoundDiscProductTrineEquatorTangentAt
public import JainFirst.Floer.RoundDiscProductTrineEquatorVariation
public import JainFirst.Floer.RoundDiscProductTrineEquatorPhysicalOrbit
import all JainFirst.Floer.RoundDiscProductClasswiseAcceptance
import all JainFirst.Floer.RoundDiscProductTrineEquatorAcceptanceGeometry
import all JainFirst.Floer.RoundDiscProductTrineEquatorMarkedLift
import all JainFirst.Floer.RoundDiscProductTrineEquatorBrane
import all JainFirst.Floer.RoundDiscProductTrineEquatorFredholm
import all JainFirst.Floer.RoundDiscProductTrineEquatorFrameGeometry
import all JainFirst.Floer.RoundDiscProductTrineEquatorSection
import all JainFirst.Floer.RoundDiscProductTrineEquatorPhysicalOrbit
import all JainFirst.Floer.RoundTrineDiscEndpointAcceptance
import all JainFirst.Floer.RoundDiscProductLinearization
import all JainFirst.Floer.Disc
import all JainFirst.Floer.DiscPotential

/-! Exact classwise acceptance for every evaluation point of the moving
round trine and genuine constant round equator. No assertion about a
moving equator, other Maslov classes, or additional product branes. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2 JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 5700000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "T" => RoundTrineAmbientModel
local notation "V₂" => EuclideanSpace ℝ (Fin 2)
local notation "V" => (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 1)
local notation "K" => closedBall (0 : ℂ) 1
local notation "Iₚ" => triangleModel.prod (𝓡 2)
local notation "Jₚ" => discProductStructure triangleProductStructure TiltedTorus.sphereStructure
local notation "Lₚ" => Set.prod triangle roundDiscSphereEquator
local notation "Br" => roundTrineEquatorEndpointBrane
local notation "W(" i ")" => RoundTrineEquatorNativeGraph (q := q) i
local notation "Yₚ" => Lp (T × V₂) q (surfaceMeasure compactDiscNorm Floer.openDisc)
local notation "B(" i "," a ")" =>
  roundDiscProductConstantClass (roundDiscSphereEquatorPoint a) (trineDiagonalBasis i)

/-- The fixed physical center realizes all of the literal endpoint clauses,
using one chosen native moving chart and the same completed product region. -/
theorem roundTrineEquatorEndpointAcceptance_atReference (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (a : Circle) :
    DiscEndpointClasswiseAcceptance (L := Lₚ) Br Jₚ B(i,a)
      (roundTrineEquatorEndpointPoint i g a) (q : ℝ≥0∞) := by
  have hqA : JainFirst.NativeInterface.AdmissibleExponent (q : ℝ≥0∞) :=
    ⟨by exact_mod_cast hq, ENNReal.coe_lt_top⟩
  refine ⟨roundTrineEquatorEndpointBrane_support, hqA, ?_⟩
  intro v
  obtain ⟨D⟩ := exists_roundTrineEquatorPhysicalMarkedLift hq i g a
  let u := roundTrineEquatorEndpointRepresentative i g a
  let p := roundTrineEquatorEndpointPoint i g a
  let m := roundDiscProductMap D.d.map (roundDiscEquatorNativeMap hq a)
  let f := roundDiscProductResidual (roundTrineDiscAmbientResidual hq i D.d.e) roundDiscEquatorNativeResidual
  let β := roundTrineEquatorNativeFrame hq i D.d a
  let slice := roundTrineEquatorNativeSlice hq i
  let o₀ := roundTrineEquatorNativeOrbit hq i 0
  let o₁ := roundTrineEquatorNativeOrbit hq i 1
  let A := roundTrineEquatorNativeDerivative (q := q) i
  let S := roundTrineEquatorNativeSlicedDerivative hq i
  have hu : DiscModuli.eval 0 (Quotient.mk _ u) = p :=
    roundTrineEquatorEndpointRepresentative_eval i g a
  have hquot : (Quotient.mk _ u : DiscModuli Jₚ 1 B(i,a)) = v.val :=
    roundTrineEquatorEndpointClass_eval_injective i a (hu.trans v.property.symm)
  have humark : u.mark 0 = ⟨1, by simp [discBoundary]⟩ :=
    Subtype.ext (roundTrineEquatorEndpointRepresentative_mark i g a)
  have hm : m 0 = u.map.val.toFun := roundTrineEquatorEndpoint_map_zero hq i g a D.d
  have href : u.map.val 1 = p.val := by
    have h : u.map.val (u.mark 0) = p.val := congrArg Subtype.val hu
    rw [humark] at h
    exact h
  have hevalPoint : BraneData.embedding Br D.y = p.val :=
    D.eval_center.trans ((congrFun hm 1).trans href)
  have hA := roundTrineEquatorNativeDerivative_regular hq i
  have hS := roundTrineEquatorNativeSlicedDerivative_regular hq i
  refine ⟨u, hquot, humark, (fun z ↦ (roundTrineAmbientPlanes i z).prod (roundDiscEquatorNativePlanes z)),
    D.U, D.core, m, β, f, slice, o₀, o₁, D.open_U, D.zero_core, D.core_subset, D.core_dense, hm,
    D.residual_smooth, D.zero_residual, D.tube, D.residual_physical, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx z hz v'
    have h := D.view_U (D.core_subset hx)
    exact roundTrineEquatorNativeFrame_tangentAt hq i D.d a x h.1 h.2 ⟨z, hz⟩ v'
  · intro x hx ξ v' hξ hv' z hz
    have h := D.view_U (D.core_subset hx)
    exact roundTrineEquatorNativeVariation hq i D.d a x v' h.1 h.2 ξ hξ hv' ⟨z, hz⟩
  · obtain ⟨C, hC, hB⟩ := exists_roundTrineEquatorNativeFrame_bounds hq i D.d a
    refine ⟨C, hC, fun x hx z hz v' ↦ ?_⟩
    have h := D.view_U hx
    exact hB x (⟨z, hz⟩ : K) h.1 h.2 v'
  · exact roundTrineEquatorNativeOrbit_raw_physical hq i D.d a 0
  · exact roundTrineEquatorNativeOrbit_raw_physical hq i D.d a 1
  · exact roundTrineEquatorNativeSlice_orbit hq i 0
  · exact roundTrineEquatorNativeSlice_orbit hq i 1
  · let Q := D.quotient
    have ht := Q.map_source D.zero_source
    have hQ : Q ⟨0, D.zero_residual⟩ = Quotient.mk _ u := D.quotient_zero
    rw [hQ] at ht
    refine ⟨Q, D.quotient_source, ht, ?_⟩
    intro x hx hz
    have hxQ : ⟨x, hz⟩ ∈ Q.source := (Set.ext_iff.1 D.quotient_source ⟨x, hz⟩).2 hx
    obtain ⟨w, hmark, hClass, heq⟩ := D.quotient_readout ⟨x, hz⟩ hxQ
    exact ⟨w, Subtype.ext hmark, heq, hClass⟩
  · refine ⟨D.y, D.eval, hevalPoint, D.eval_readout, ?_⟩
    have hDim : Module.finrank ℝ (BraneData.modelSpace Br) = 4 := by
      change Module.finrank ℝ V = 4
      simp
    have hIdx : A.index = (Module.finrank ℝ (BraneData.modelSpace Br) : ℤ) + 2 := by
      rw [hDim]
      exact hA.2.1
    have hSIdx : ContinuousLinearMap.index (𝕜 := ℝ) (E := slice.ker) (F := Yₚ) S =
        (Module.finrank ℝ (BraneData.modelSpace Br) : ℤ) := by
      rw [hDim]
      exact hS.2.1
    exact roundDiscEndpointOperatorAssembly
      (X := W(i)) (Y := Yₚ) (E := V) f A slice.ker D.eval o₀ o₁
      (Module.finrank ℝ (BraneData.modelSpace Br)) D.residual_derivative D.eval_derivative
      (roundTrineEquatorNativeDerivative_orbit_zero hq i 0)
      (roundTrineEquatorNativeDerivative_orbit_zero hq i 1)
      hA.1 hIdx hS.1 hSIdx hS.2.2 D.eval_kernel_onto

/-- At every actual point of the product brane, the complete literal
classwise endpoint predicate holds in the chosen trine class times zero
equator class. No chart data or regularity hypotheses are required. -/
theorem roundTrineEquatorEndpointAcceptance (hq : 2 < q) (i : Fin 3) (a₀ : Circle) (p : Lₚ) :
    DiscEndpointClasswiseAcceptance (L := Lₚ) Br Jₚ B(i,a₀) p (q : ℝ≥0∞) := by
  obtain ⟨g, a, hB, hp⟩ := exists_roundTrineEquatorEndpoint_rotation i a₀ p
  rw [hB, hp]
  exact roundTrineEquatorEndpointAcceptance_atReference hq i g a

end JainFirst.NativeInterface.V2
