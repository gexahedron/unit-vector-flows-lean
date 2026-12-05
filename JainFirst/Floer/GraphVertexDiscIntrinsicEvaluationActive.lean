module

public import JainFirst.Floer.GraphDiscNativeEvaluation
public import JainFirst.Floer.GraphVertexDiscNativeMarkedActive
public import JainFirst.Floer.RoundTrineDiscEndpointAcceptance
import all JainFirst.Floer.GraphDiscNativeEvaluation
import all JainFirst.Floer.GraphVertexDiscNativeMarkedActive
import all JainFirst.Floer.RoundTrineDiscEndpointAcceptance
import all JainFirst.Floer.RoundTrineDiscLiftedEvaluation
import all JainFirst.Floer.RoundTrineDiscOffShellChart
import all JainFirst.Native.TrineDiscEvaluationHomeomorph

/-!
# Intrinsic evaluation of the selected active trine section

The off-shell chart is selected before either construction.  The native
marked quotient and the intrinsic marked evaluation use that same map,
actual operator and normalization.  Only the evaluation neighbourhood is
intersected with the neighbourhood retained by the quotient construction.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 150000

local instance graphVertexDiscIntrinsicEvaluationActiveSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)

/-- Retain the actual off-shell frame and the inclusion of source tubes
when constructing the original marked quotient.  The heterogeneous frame
identity records the dependence of the frame type on the retained map. -/
theorem exists_graphActiveTrineRetainedNativeMarkedSection_of_chart (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (d : RoundTrineDiscOffShellChart hq i g) :
    ∃ D : GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) (roundTrineAmbientPlanes i)
      triangleProductStructure (triangleRotatedReference i g) 5,
      D.map = d.map ∧ HEq D.frame d.frame ∧ D.U ⊆ d.U ∧
      D.residual = roundTrineDiscAmbientResidual hq i d.e ∧
      D.linearization = roundTrineAmbientResidualL i ∧
      D.normalization.slice = roundTrineDiscAmbientSlice hq i := by
  let d₀ := graphActiveTrinePhysicalSlicedSectionOfChart hq i g d
  obtain ⟨hzero, Q, hQ₀, hQ, hQR⟩ :=
    exists_roundTrineDiscMarkedReturnQuotientChart hq i g d.e d.e_zero_mem d.e_zero d.e_flat
  obtain ⟨W, C, hW, hW₀, hWU, hCS, hC₀, hClose⟩ :=
    exists_roundTrineDiscAmbientMarkedQuotient_of_weakChart
      hq i g d.e (roundTrineDiscAmbientResidual hq i d.e) d.residual_zero hzero
      d.U d.open_U (d.core_subset d.zero_core) d.map d.residual_zero_iff
      d.map_readout Q hQ₀ hQ (fun x hx ↦ (hQR x hx).2)
  let D := d₀.restrictOpen W hW hW₀ hWU
  let result : GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) (roundTrineAmbientPlanes i)
      triangleProductStructure (triangleRotatedReference i g) 5 := {
    toGraphDiscPhysicalSlicedSection := D
    reference_mark := Subtype.ext (triangleRotatedReference_mark i g)
    zeroChart := C
    zeroChart_source := hCS
    zeroChart_at_zero := hC₀
    zeroChart_physical := by
      intro x hx
      obtain ⟨u, hm, hp, hq⟩ := hClose x hx
      exact ⟨u, Subtype.ext hm, hp, hq⟩ }
  exact ⟨result, rfl, HEq.rfl, hWU, rfl, rfl, rfl⟩

/-- One selected off-shell trine chart supplies both the original marked
quotient and the literal intrinsic evaluation onto its own sliced kernel. -/
theorem exists_graphActiveTrineIntrinsicSection_of_chart (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (d : RoundTrineDiscOffShellChart hq i g) :
    ∃ D : GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) (roundTrineAmbientPlanes i)
      triangleProductStructure (triangleRotatedReference i g) 5,
      D.map = d.map ∧ HEq D.frame d.frame ∧ D.U ⊆ d.U ∧
      D.residual = roundTrineDiscAmbientResidual hq i d.e ∧
      D.linearization = roundTrineAmbientResidualL i ∧
      D.normalization.slice = roundTrineDiscAmbientSlice hq i ∧
      Nonempty (GraphDiscNativeEvaluation (X := D.normalization.slice.ker) Iₜ (fun a : TrineLevel ↦ a.val)
        (Subtype.val ⁻¹' D.U) (fun x z ↦ D.map x.val z)
        (D.linearization.comp D.normalization.slice.ker.subtypeL)) := by
  let σ := roundTrineDiscAmbientSlice hq i
  let A := roundTrineDiscAmbientSlicedResidualL hq i
  let l := (roundTrineDiscAmbientWeakEquiv hq i).toContinuousLinearMap
  have hL : ∀ a : TrineSplitPlane, ∃ x : σ.ker,
      A x = 0 ∧ roundTrineDiscAffineTraceFromWeakL hq i l σ.ker x = a := by
    intro a
    obtain ⟨x, hx, ha⟩ := (roundTrineDiscAmbientSliced_regular hq i).2.2.1 a
    exact ⟨x, hx,
      (congrArg (fun L ↦ L x) (roundTrineDiscEndpoint_sameFirstTrace hq i)).trans ha⟩
  obtain ⟨U, y, eval, hU, h0, _, hy, he0, hLift, hDer, hOnto⟩ :=
    exists_roundTrineDiscLiftedEvaluation_of_weakReadout
      (X := RoundTrineDiscAmbientGraph (q := q) i)
      (Y := Lp RoundTrineAmbientModel q μ)
      hq i g d.e d.e_smooth d.e_derivative d.open_U (d.core_subset d.zero_core)
      l d.region_mapsTo d.map d.map_readout σ.ker A hL
  let e : GraphDiscNativeEvaluation (X := σ.ker) Iₜ (fun a : TrineLevel ↦ a.val)
      (Subtype.val ⁻¹' U) (fun x : σ.ker ↦ d.map x.val)
      ((roundTrineAmbientResidualL i).comp σ.ker.subtypeL) := {
    region := Subtype.val ⁻¹' U
    open_region := hU.preimage continuous_subtype_val
    zero_mem := h0
    region_subset := fun _ hx ↦ hx
    centre := y
    centre_map := hy
    evaluation := eval
    evaluation_zero := he0
    lift := hLift
    derivative := fderiv ℝ eval 0
    hasFDerivAt_zero := hDer
    kernel_onto := hOnto }
  obtain ⟨D, hm, hf, hDU, hr, hA, hσ⟩ :=
    exists_graphActiveTrineRetainedNativeMarkedSection_of_chart hq i g d
  refine ⟨D, hm, hf, hDU, hr, hA, hσ, ?_⟩
  rw [hσ, hm, hA]
  exact ⟨e.restrictBase (Subtype.val ⁻¹' D.U)
    (D.open_U.preimage continuous_subtype_val) (D.core_subset D.zero_core)⟩

/-- Every active original trine branch has one marked physical section
whose actual sliced kernel maps onto the original smooth brane chart. -/
theorem exists_graphActiveTrineIntrinsicSection (hq : 2 < q)
    (i : Fin 3) (a : TrineLevel) :
    ∃ D : GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) (roundTrineAmbientPlanes i)
      triangleProductStructure (triangleClassMarkedSection i a) 5,
      Nonempty (GraphDiscNativeEvaluation (X := D.normalization.slice.ker) Iₜ (fun b : TrineLevel ↦ b.val)
        (Subtype.val ⁻¹' D.U) (fun x z ↦ D.map x.val z)
        (D.linearization.comp D.normalization.slice.ker.subtypeL)) := by
  obtain ⟨d⟩ := exists_roundTrineDiscOffShellChart hq i (trineEvaluationRotation i a)
  obtain ⟨D, _, _, _, _, _, _, he⟩ := exists_graphActiveTrineIntrinsicSection_of_chart hq i
    (trineEvaluationRotation i a) d
  exact ⟨D, he⟩

end JainFirst.NativeInterface.V2
