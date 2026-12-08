module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckNativeTraceOperator
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTraceSpan
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients

/-! Read the actual native trace range through the original finite
feature operator. The two compatible-axis tangent characterizations are
used in the actual marked edge frame, not in a substitute fixed plane. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Module Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (u.straightened axes))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "χ" => mixedStageCompatibleCoreSpatialFeatureMap G axes u T
local notation "F" => mixedStageCompatibleCoreSpatialAmbient G φ axes u
local notation "dι" => (mfderiv Iₛ Iₐ (sphereProductInclusion D))

private theorem native_trace_sideCoord (side : Bool) (s : ℝ) :
    (stripParameter s, chordParameter (mixedStageCompatibleCoreSpatialTraceTime side)) =
      (stripParameter s, if side then chordFinish else chordStart) := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  cases side
  · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Icc 0 1 by norm_num))
  · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ Icc 0 1 by norm_num))

/-- The range of the same continuous finite feature operator is the
literal original curved plane, on either genuine physical boundary. -/
theorem nativeDiscNeckFeatureTrace_range_at_edge (side : Bool) (s : ℝ) :
    (nativeDiscNeckFeatureTrace G φ axes u side
      (χ (s,mixedStageCompatibleCoreSpatialTraceTime side))).range =
      mixedStageCompatibleCoreSpatialPlanes G φ axes u T side s := by
  let t := mixedStageCompatibleCoreSpatialTraceTime side
  let q : Square := (stripParameter s, chordParameter t)
  let a := (χ (s,t),(0 : Fibre))
  let y := mixedStageCompatibleCoreSpatialEdgePoint G axes u side s
  let e := mixedStageCompatibleCoreSpatialEdgeFrame G axes u T side s
  let A := nativeDiscNeckAxisSpace G φ (stage := stage) side
  let D₀ := nativeDiscNeckFeatureTrace G φ axes u side (χ (s,t))
  have hy : F a = sphereProductInclusion D y := by
    have hh := congrFun (mixedStageCompatibleCoreSpatialAmbient_eq_compactTube G φ axes u T q) 0
    change F a = sphereProductInclusion D (mixedStageCompatibleCoreSpatialCompactTube G φ axes u T (q,0)) at hh
    rw [mixedStageCompatibleCoreSpatialCompactTube_zero,show q = _ from native_trace_sideCoord side s,
      ← mixedStageCompatibleCoreSpatialEdgePoint_eq_section G axes u side s] at hh
    exact hh
  have hDom : a ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u := by
    refine ⟨mixedStageCompatibleCoreSpatialFiberDerivative_center_injective G φ axes u T q,?_⟩
    rw [hy]
    exact sphereProductInclusion_mem_ambientOpen D y
  have hR (v : Fibre) : mixedStageCompatibleCoreSpatialRead G φ axes u a (dι y (e v)) = v := by
    change mixedStageCompatibleCoreSpatialRead G φ axes u
      (χ (s,mixedStageCompatibleCoreSpatialTraceTime side),0) (dι y (e v)) = v
    rw [← mixedStageCompatibleCoreSpatialVertical_eq_edgeFrame G φ axes u T side s v]
    exact mixedStageCompatibleCoreSpatialRead_apply G φ axes u a hDom v
  have hApply (η : A) : D₀ η = mixedStageCompatibleCoreSpatialRead G φ axes u a
      (graphAxisAmbientVelocity (sphereProductInclusion D y) η.val) := by
    change mixedStageCompatibleCoreSpatialRead G φ axes u a
      (graphAxisAmbientVelocity (F a) η.val) = _
    rw [hy]
  have hB := mixedStageCompatibleCoreSpatialEdgePoint_support G φ axes u side s
  have hTangent (v : TangentSpace Iₛ y) :
      (mixedStageBoundaryBrane G φ stage side).TangentAt y v ↔
        ∃ η : A, graphAxisAmbientVelocity (sphereProductInclusion D y) η.val = dι y v := by
    cases side
    · exact graphTangentAt_iff_exists_compatible_axis G φ .vertex y hB v
    · exact mixedStageTangentAt_iff_exists_compatible_axis stage y hB v
  ext v
  rw [mixedStageCompatibleCoreSpatialPlanes_mem G φ axes u T side s]
  change (∃ η : A, D₀ η = v) ↔ (mixedStageBoundaryBrane G φ stage side).TangentAt y (e v)
  rw [hTangent]
  constructor
  · rintro ⟨η,rfl⟩
    let b : Ambient := fun d ↦ toLp 2 (η.val d)
    let v₀ := (sphereProductForm D).hamiltonianVectorField (sphereProductHeight b) y
    refine ⟨η,?_⟩
    have hη : graphAxisAmbientVelocity (sphereProductInclusion D y) η.val = dι y v₀ :=
      (graphAxisAmbientVelocity_eq_heightField _ _).trans (spatialAmbientHeightField_eq D b y)
    have hD₀ : D₀ η = e.symm v₀ := by
      rw [hApply,hη]
      exact (congrArg (fun z ↦ mixedStageCompatibleCoreSpatialRead G φ axes u a (dι y z))
        (e.apply_symm_apply v₀)).symm.trans (hR _)
    rw [hD₀,e.apply_symm_apply]
    exact hη
  · rintro ⟨η,hη⟩
    exact ⟨η,(hApply η).trans ((congrArg (mixedStageCompatibleCoreSpatialRead G φ axes u a) hη).trans (hR v))⟩

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.nativeDiscNeckFeatureTrace_range_at_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.nativeDiscNeckFeatureTrace_range_at_edge
