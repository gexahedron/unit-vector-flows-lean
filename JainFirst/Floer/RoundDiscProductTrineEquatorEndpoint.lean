module

public import JainFirst.Floer.RoundDiscEndpointChart
public import JainFirst.Floer.RoundDiscProductTrineEquatorAcceptanceGeometry
public import JainFirst.Floer.RoundDiscProductTrineEquatorTangentAt
public import JainFirst.Floer.RoundDiscProductTrineEquatorVariation
public import JainFirst.Floer.RoundDiscProductTrineEquatorSectionMarked
public import JainFirst.Floer.RoundDiscProductTrineEquatorPhysicalOrbit
public import JainFirst.Floer.RoundDiscProductTrineEquatorLiftedEvaluation
import all JainFirst.Floer.RoundDiscEndpointChart
import all JainFirst.Floer.RoundDiscProductTrineEquatorBrane
import all JainFirst.Floer.RoundDiscProductTrineEquatorSectionMarked
import all JainFirst.Floer.RoundDiscProductTrineEquatorPhysicalOrbit
import all JainFirst.Floer.RoundDiscProductTrineEquatorLiftedEvaluation
import all JainFirst.Floer.RoundTrineDiscEndpointAcceptance
import all JainFirst.Floer.RoundDiscProductLinearization
import all JainFirst.Floer.RoundDiscProductTrineEquatorFredholm
import all JainFirst.Floer.RoundDiscProductTube
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! Assemble all original endpoint-chart clauses for a moving round trine
with one constant equator, retaining the same physical tube, nonlinear
section, marked source quotient, orbit jets and lifted brane evaluation. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 170000

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "μ" => surfaceMeasure compactDiscNorm openDisc
local notation "jet" => surfaceJet compactDiscNorm closedDisc
local notation "Iₚ" => triangleModel.prod (𝓡 2)
local notation "Jₑ" => TiltedTorus.sphereStructure
local notation "Jₚ" => discProductStructure triangleProductStructure Jₑ
local notation "Β(" i "," a ")" => roundDiscProductConstantClass (roundDiscSphereEquatorPoint a) (trineDiagonalBasis i)
local notation "W(" i ")" => RoundTrineEquatorNativeGraph (q := q) i
local notation "E(" i ")" => roundDiscProductDomainEquiv (p := (q : ℝ≥0∞))
  (roundTrineAmbientPlanes i) roundDiscEquatorNativePlanes
local notation "m(" hq "," d "," a ")" =>
  roundDiscProductMap (RoundTrineDiscOffShellChart.map d) (roundDiscEquatorNativeMap hq a)
local notation "f(" hq "," i "," d ")" =>
  roundDiscProductResidual (roundTrineDiscAmbientResidual hq i (RoundTrineDiscOffShellChart.e d)) roundDiscEquatorNativeResidual

/-- Compatibility name for the same actual current normalized product representative. -/
def roundTrineEquatorEndpointReference (i : Fin 3) (g : TriangleRotationGroup) (a : Circle) :
    MarkedDisc Jₚ 1 Β(i,a) :=
  roundTrineEquatorEndpointRepresentative i g a

-- Reuse the current roundTrineEquatorEndpointPoint. It is not redeclared.

/-- Complete original endpoint-chart conditions for the actual normalized
moving-trine/constant-equator reference, for every admissible finite exponent. -/
theorem roundTrineEquatorEndpointReference_chart (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (a : Circle) :
    DiscEndpointChart roundTrineEquatorEndpointBrane Jₚ
      (roundTrineEquatorEndpointReference i g a)
      (roundTrineEquatorEndpointPoint i g a) (q : ℝ≥0∞) := by
  let u := roundTrineEquatorEndpointReference i g a
  let p := roundTrineEquatorEndpointPoint i g a
  have humark : u.mark 0 = ⟨1, by simp [discBoundary]⟩ :=
    Subtype.ext (triangleRotatedReference_mark i g)
  obtain ⟨d, U₀, core₀, h₀, C, ho₀, hc₀, hcU, hDense, hTube, hSmooth, hDer,
    hPhysical, hSrc, hC₀, hCref, hCclose⟩ := exists_roundTrineEquatorPhysicalMarkedSection hq i g a
  let E := E(i)
  let σ := roundTrineEquatorNativeSlice hq i
  let f := f(hq,i,d)
  let m := m(hq,d,a)
  let Z := {x : σ.ker // f x.val = 0}
  obtain ⟨Ueval, y, eval, hEvalOpen, hEval₀, _, hy, hEval, hEvalDer, hEvalOnto⟩ :=
    exists_roundTrineEquatorNativeLiftedEvaluation hq i d a
  obtain ⟨heOpen, heCore₀, heCoreU, _, _⟩ := roundDiscEquatorNative_tubularRealization hq a
  let V := Ueval ∩ E ⁻¹' (d.U ×ˢ roundDiscEquatorNativeRegion hq)
  have hV : IsOpen V := hEvalOpen.inter ((d.open_U.prod heOpen).preimage E.continuous)
  have hV₀ : (0 : W(i)) ∈ V := by
    refine ⟨hEval₀, ?_⟩
    change E 0 ∈ d.U ×ˢ roundDiscEquatorNativeRegion hq
    rw [E.map_zero]
    exact ⟨d.core_subset d.zero_core, heCoreU heCore₀⟩
  let U := U₀ ∩ V
  let core := V ∩ core₀
  have hU₀ : (0 : W(i)) ∈ U := ⟨hcU hc₀, hV₀⟩
  have hcoreU : core ⊆ U := fun _ h ↦ ⟨hcU h.2, h.1⟩
  have hcoreDense : U ⊆ closure core := fun _ h ↦ hV.inter_closure ⟨h.2, hDense h.1⟩
  let coord : Z → W(i) := fun x ↦ x.val.val
  have hcoord : Continuous coord := continuous_subtype_val.comp continuous_subtype_val
  let Q := C.restr (coord ⁻¹' V)
  have hQsource : Q.source = {x : Z | x.val.val ∈ U} := by
    rw [OpenPartialHomeomorph.restr_source' C (coord ⁻¹' V) (hV.preimage hcoord), hSrc]
    rfl
  have hQ₀ : (⟨0, h₀⟩ : Z) ∈ Q.source := by rw [hQsource]; exact hU₀
  have hm₀ : m 0 = u.map.val.toFun :=
    roundTrineEquatorEndpoint_map_zero hq i g a d
  have hpoint : m 0 1 = p.val := by
    have href : u.map.val 1 = p.val := by
      have he : u.map.val (u.mark 0) = p.val :=
        congrArg Subtype.val (roundTrineEquatorEndpointRepresentative_eval i g a)
      rw [humark] at he
      exact he
    exact (congrFun hm₀ 1).trans href
  have hTube' : TubularChartRealization (I := Iₚ) closedDisc μ (q : ℝ≥0∞) jet
      (ContinuousLinearMap.id ℝ _) (W(i)).subtypeL (fun _ ↦ (0 : Fin 0 → ℝ)) U core m := by
    obtain ⟨value, tube, r, hr, hR, hCore, hT, hMap, hInj⟩ := hTube
    refine ⟨value, tube, r, hr, hR, fun x hx ↦ hCore x hx.2, hT.mono ?_,
      fun x hx ↦ hMap x hx.1, fun x hx ↦ hInj x hx.1⟩
    rintro z ⟨⟨x, hx, hp⟩, hz, hv⟩
    exact ⟨⟨x, hx.1, hp⟩, hz, hv⟩
  refine ⟨(fun z ↦ (roundTrineAmbientPlanes i z).prod (roundDiscEquatorNativePlanes z)),
    U, core, m, roundTrineEquatorNativeFrame hq i d a, f, σ,
    roundTrineEquatorNativeOrbit hq i 0, roundTrineEquatorNativeOrbit hq i 1,
    ho₀.inter hV, ⟨hV₀, hc₀⟩, hcoreU, hcoreDense, hm₀,
    hSmooth.mono inter_subset_left, h₀, hTube', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx ↦ hPhysical x hx.2
  · intro x hx z hz v
    exact roundTrineEquatorNativeFrame_tangentAt hq i d a x
      hx.1.2.1 hx.1.2.2 ⟨z, hz⟩ v
  · intro x hx ξ v hξ hv z hz
    exact roundTrineEquatorNativeVariation hq i d a x v hx.1.2.1 hx.1.2.2 ξ hξ hv ⟨z, hz⟩
  · obtain ⟨M, hM, hBounds⟩ := exists_roundTrineEquatorNativeFrame_bounds hq i d a
    exact ⟨M, hM, fun x hx z hz v ↦ hBounds x ⟨z, hz⟩ hx.2.2.1 hx.2.2.2 v⟩
  · exact roundTrineEquatorNativeOrbit_raw_physical hq i d a 0
  · exact roundTrineEquatorNativeOrbit_raw_physical hq i d a 1
  · exact roundTrineEquatorNativeSlice_orbit hq i 0
  · exact roundTrineEquatorNativeSlice_orbit hq i 1
  · refine ⟨Q, hQsource, ?_, ?_⟩
    · have h := Q.map_source hQ₀
      change C ⟨0, h₀⟩ ∈ Q.target at h
      rw [hCref] at h
      exact h
    · intro x hx hf
      have hxC : (⟨x, hf⟩ : Z) ∈ C.source := by rw [hSrc]; exact hx.1
      obtain ⟨_, w, hw, hEq, hMap⟩ := hCclose ⟨x, hf⟩ hxC
      exact ⟨w, Subtype.ext hw, hMap, hEq⟩
  · refine ⟨y, eval, hy.trans hpoint, fun x hx ↦ hEval x hx.2.1, ?_⟩
    obtain ⟨hFred, hIdx, _⟩ := roundTrineEquatorNativeDerivative_regular hq i
    obtain ⟨hSFred, hSIdx, hOnto⟩ := roundTrineEquatorNativeSlicedDerivative_regular hq i
    have hDim : Module.finrank ℝ roundTrineEquatorEndpointBrane.modelSpace = 4 := by
      change Module.finrank ℝ ((Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 1)) = 4
      simp
    apply roundDiscEndpointOperatorAssembly f (roundTrineEquatorNativeDerivative i) σ.ker eval
      (roundTrineEquatorNativeOrbit hq i 0) (roundTrineEquatorNativeOrbit hq i 1)
      (Module.finrank ℝ roundTrineEquatorEndpointBrane.modelSpace) hDer hEvalDer
      (roundTrineEquatorNativeDerivative_orbit_zero hq i 0)
      (roundTrineEquatorNativeDerivative_orbit_zero hq i 1) hFred
      (by rw [hDim]; exact hIdx) hSFred (by rw [hDim]; exact hSIdx) hOnto hEvalOnto

end JainFirst.NativeInterface.V2
