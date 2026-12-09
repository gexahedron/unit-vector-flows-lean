module

public import JainFirst.Native.CompactDiscTrineNonlinear
import all JainFirst.Native.CompactDiscTrineNonlinear
import all JainFirst.Native.CompactDiscTrineNonlinearCore
import all JainFirst.DiscSobolev

/-!
# The native triangle-disc branch with its literal marked value

The tangent readout is a local coordinate on the actual curved trine boundary.
Consequently the native equation/evaluation inverse supplies a smooth local
branch with a prescribed literal boundary value, and uniqueness holds in an
open neighbourhood in the native source slice. No source normalization map or
continuity of its choice is used.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open JainFirst.DiscSobolev JainFirst.Native.BlockG2 JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

private local instance : Module ℝ TrineComplexCoordinates :=
  Module.restrictScalars ℝ ℂ TrineComplexCoordinates

private local instance : NormedSpace ℝ TrineComplexCoordinates :=
  NormedSpace.restrictScalars ℝ ℂ TrineComplexCoordinates

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (i : Fin 3)
  (planes : ℂ → Submodule ℝ TrineComplexCoordinates)
  (hplanes : ∀ w : Circle, planes w = triangleTangentPlanesOf (triangleFactorRotation i) w)

/-- Near the reference trine point, each actual boundary point has one
native sliced solution with that literal marked value. The solution varies
smoothly in the ambient boundary coordinates at the reference point. -/
theorem exists_compactTrineLiteralMarkedBranch :
    ∃ (e : OpenPartialHomeomorph (CompactDiscW1p (p := (q : ℝ≥0∞)) planes)
        (boundaryMapSet hq (triangleChartLagrangian i)))
      (U : Set (compactTrineSlice (triangleFactorRotation i) hq planes hplanes).ker)
      (V : Set TrineComplexCoordinates)
      (branch : TrineComplexCoordinates →
        (compactTrineSlice (triangleFactorRotation i) hq planes hplanes).ker),
      e 0 = triangleBoundaryDisc hq i ∧ IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧
      triangleDiscCoordinates i 1 ∈ V ∧ branch (triangleDiscCoordinates i 1) = 0 ∧
      ContDiffOn ℝ ∞ branch V ∧
      ContDiffAt ℝ ∞ branch (triangleDiscCoordinates i 1) ∧
      (∀ x ∈ U, x.val ∈ e.source) ∧
      (∀ p ∈ V, p ∈ triangleChartLagrangian i →
        branch p ∈ U ∧ dbarL (e (branch p).val).val = 0 ∧
        representativeL hq (e (branch p).val).val (circleInclusion 1) = p) ∧
      (∀ p ∈ V, p ∈ triangleChartLagrangian i → ∀ x ∈ U,
        (dbarL (e x.val).val = 0 ∧ representativeL hq (e x.val).val (circleInclusion 1) = p) ↔
          x = branch p) := by
  obtain ⟨e, U₀, V₀, b, hb, hU₀, hU₀0, hV₀, hV₀0, hb0, hbOn, hbC, hsource, hvalues, huniq⟩ :=
    exists_compactTrineMarkedBranch hq i planes hplanes
  obtain ⟨W, hW, haW, hinj⟩ := exists_markedBoundaryReadout_neighbourhood i
  let a := triangleDiscCoordinates i 1
  let S := (compactTrineSlice (triangleFactorRotation i) hq planes hplanes).ker
  let mark : S → TrineComplexCoordinates :=
    fun x ↦ representativeL hq (e x.val).val (circleInclusion 1)
  have hmark0 : mark 0 = a := by
    change representativeL hq (e 0).val (circleInclusion 1) = _
    rw [hb]
    exact representativeL_triangleDiscSobolev hq i (circleInclusion 1)
  have hmarkC : ContinuousOn mark U₀ := by
    let R := (ContinuousMap.evalCLM ℝ (circleInclusion 1)).comp
      (representativeL (E := TrineComplexCoordinates) hq)
    exact R.continuous.comp_continuousOn (continuous_subtype_val.comp_continuousOn
      (e.continuousOn.comp continuous_subtype_val.continuousOn hsource))
  let U := U₀ ∩ mark ⁻¹' W
  have hU : IsOpen U := hmarkC.isOpen_inter_preimage hU₀ hW
  have hU0 : (0 : S) ∈ U := by
    refine ⟨hU₀0, ?_⟩
    change mark 0 ∈ W
    rw [hmark0]
    exact haW
  let eta : TrineComplexCoordinates → TrineSplitPlane := fun p ↦ markedBoundaryReadout i (p - a)
  have heta0 : eta a = 0 := by simp [eta]
  have heta : ContDiff ℝ ∞ eta :=
    (markedBoundaryReadout i).contDiff.comp (contDiff_id.sub contDiff_const)
  let branch := b ∘ eta
  have hba : branch a = 0 := by
    change b (eta a) = 0
    rw [heta0, hb0]
  have hbranch : ContDiffAt ℝ ∞ branch a := by
    have hbc : ContDiffAt ℝ ∞ b (eta a) := by rwa [heta0]
    exact hbc.comp a heta.contDiffAt
  have hbranchU : ∀ᶠ p in 𝓝 a, branch p ∈ U := by
    apply hbranch.continuousAt.preimage_mem_nhds
    rw [hba]
    exact hU.mem_nhds hU0
  have hetaV : ∀ᶠ p in 𝓝 a, eta p ∈ V₀ := by
    apply heta.continuous.continuousAt.preimage_mem_nhds
    rw [heta0]
    exact hV₀.mem_nhds hV₀0
  have hN : W ∩ {p | branch p ∈ U ∧ eta p ∈ V₀} ∈ 𝓝 a :=
    Filter.inter_mem (hW.mem_nhds haW) (hbranchU.and hetaV)
  obtain ⟨V, hVsub, hV, haV⟩ := _root_.mem_nhds_iff.1 hN
  have hVs (p : TrineComplexCoordinates) (hp : p ∈ V) :
      p ∈ W ∧ branch p ∈ U ∧ eta p ∈ V₀ := hVsub hp
  have hsolution (p : TrineComplexCoordinates) (hp : p ∈ V)
      (hpL : p ∈ triangleChartLagrangian i) :
      branch p ∈ U ∧ dbarL (e (branch p).val).val = 0 ∧ mark (branch p) = p := by
    have hv := hvalues (eta p) (hVs p hp).2.2
    refine ⟨(hVs p hp).2.1, hv.2.2.1, ?_⟩
    apply hinj (mark (branch p)) (hVs p hp).2.1.2 p (hVs p hp).1
    · exact (e (branch p).val).property 1
    · exact hpL
    · have h := hv.2.2.2
      change markedBoundaryReadout i
        (mark (branch p) - representativeL hq (e 0).val (circleInclusion 1)) = eta p at h
      change markedBoundaryReadout i (mark (branch p) - a) = eta p
      rwa [show representativeL hq (e 0).val (circleInclusion 1) = a from hmark0] at h
  refine ⟨e, U, V, branch, hb, hU, hU0, hV, haV, hba,
    hbOn.comp heta.contDiffOn (fun p hp ↦ (hVs p hp).2.2), hbranch,
    fun x hx ↦ hsource x hx.1, fun p hp hpL ↦ hsolution p hp hpL, ?_⟩
  intro p hp hpL x hx
  constructor
  · rintro ⟨hz, hm⟩
    apply (huniq (eta p) (hVs p hp).2.2 x hx.1).1
    refine ⟨hz, ?_⟩
    change markedBoundaryReadout i
      (mark x - representativeL hq (e 0).val (circleInclusion 1)) = eta p
    rw [show representativeL hq (e 0).val (circleInclusion 1) = a from hmark0]
    rw [show mark x = p from hm]
  · rintro rfl
    exact (hsolution p hp hpL).2

end JainFirst.NativeInterface.V2
