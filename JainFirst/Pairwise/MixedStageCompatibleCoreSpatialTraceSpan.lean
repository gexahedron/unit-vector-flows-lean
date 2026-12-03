module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialSymplecticFrame
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
public import JainFirst.Pairwise.MixedStageCompatibleAxisSpan
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialSymplecticFrame
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.NativeInterface.V2.Application

/-!
# Smooth finite spans of the actual mixed-stage boundary planes

The vertex and the proper-stage support each have a fixed axis module. The
smooth velocity families, read through the actual finite-feature inverse, span
exactly the two native moving traces.
-/

public noncomputable section

open Function Manifold Matrix Metric Module Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (u.straightened axes))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "σ" => sphereProductForm D
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "χ" => mixedStageCompatibleCoreSpatialFeatureMap G axes u T
local notation "F" => mixedStageCompatibleCoreSpatialAmbient G φ axes u
local notation "dom" => mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "dι" => (mfderiv Iₛ Iₐ (sphereProductInclusion D))
local notation "point" => mixedStageCompatibleCoreSpatialEdgePoint G axes u
local notation "frame" => mixedStageCompatibleCoreSpatialEdgeFrame G axes u T
local notation "planes" => mixedStageCompatibleCoreSpatialPlanes G φ axes u T

/-- The physical transverse coordinate of a strip edge. -/
@[expose] def mixedStageCompatibleCoreSpatialTraceTime (side : Bool) : ℝ := if side then 1 else 0

private theorem sideCoord (side : Bool) (s : ℝ) :
    (stripParameter s, chordParameter (mixedStageCompatibleCoreSpatialTraceTime side)) =
      (stripParameter s, if side then chordFinish else chordStart) := by
  refine Prod.ext ?_ ?_
  · rfl
  · apply Subtype.ext
    cases side
    · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Icc 0 1 by norm_num))
    · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ Icc 0 1 by norm_num))

omit [Fintype V] [DecidableEq E] in
theorem mixedStageCompatibleCoreSpatialEdgePoint_eq_section (side : Bool) (s : ℝ) :
    point side s = u.map (stripParameter s, if side then chordFinish else chordStart) := by
  cases side
  · change chordFlow (mixedStageRoundData axes) 0 0 (u.map (stripParameter s, chordStart)) =
      u.map (stripParameter s, chordStart)
    rw [chordFlow_self]
  · exact mixedStageCompatibleCoreSpatialCentrePoint_eq G axes u (stripParameter s, chordFinish)

omit [Fintype V] [DecidableEq E] in
private theorem mixedStageCompatibleCoreSpatialEdgeFeature_eq_inclusion (side : Bool) (s : ℝ) :
    F (χ (s, mixedStageCompatibleCoreSpatialTraceTime side), 0) = sphereProductInclusion D (point side s) := by
  let q : Square := (stripParameter s, chordParameter (mixedStageCompatibleCoreSpatialTraceTime side))
  have h := congrFun (mixedStageCompatibleCoreSpatialAmbient_eq_compactTube G φ axes u T q) 0
  change F (χ (s, mixedStageCompatibleCoreSpatialTraceTime side), 0) =
    sphereProductInclusion D (mixedStageCompatibleCoreSpatialCompactTube G φ axes u T (q, 0)) at h
  rw [mixedStageCompatibleCoreSpatialCompactTube_zero, show q = _ from sideCoord side s,
    ← mixedStageCompatibleCoreSpatialEdgePoint_eq_section G axes u side s] at h
  exact h

omit [Fintype V] [DecidableEq E] in
private theorem mixedStageCompatibleCoreSpatialEdgeFeature_mem_domain (side : Bool) (s : ℝ) :
    (χ (s, mixedStageCompatibleCoreSpatialTraceTime side), 0) ∈ dom := by
  refine ⟨mixedStageCompatibleCoreSpatialFiberDerivative_center_injective G φ axes u T _, ?_⟩
  rw [mixedStageCompatibleCoreSpatialEdgeFeature_eq_inclusion G φ axes u T]
  exact sphereProductInclusion_mem_ambientOpen D _

omit [Fintype V] [DecidableEq E] in
/-- The centre vertical derivative on each edge is the literal frame
used in the definition of the native trace plane. -/
theorem mixedStageCompatibleCoreSpatialVertical_eq_edgeFrame (side : Bool) (s : ℝ) (v : Fibre) :
    fiberDerivative F (χ (s, mixedStageCompatibleCoreSpatialTraceTime side), 0) v = dι (point side s) (frame side s v) := by
  let q : Square := (stripParameter s, if side then chordFinish else chordStart)
  have hq : χ (s, mixedStageCompatibleCoreSpatialTraceTime side) = mixedStageCompatibleCoreSpatialFeatures G axes u T q := by
    unfold mixedStageCompatibleCoreSpatialFeatureMap
    rw [sideCoord]
  have hP : point side s = u.map q := mixedStageCompatibleCoreSpatialEdgePoint_eq_section G axes u side s
  have hE : (show Fibre from mixedStageCompatibleCoreSpatialCentreFrame G axes u T q v) =
      (show Fibre from frame side s v) := by
    have h := mixedStageCompatibleCoreSpatialCentreFrame_apply G axes u T q v
    cases side
    · let A := mixedStageRoundData axes
      let R := TiltedTorus.productRotation (fun d ↦ sphereHeightRotation (axes d) 0)
      have hR : (R : P → P) = id := by
        funext y
        have hFlow := chordFlow_eq_productRotation_of_height A axes (by rfl) 0 0
        rw [sub_zero] at hFlow
        exact (congrFun hFlow y).symm.trans (chordFlow_self A 0 y)
      change _ = mfderiv Iₛ Iₛ (R : P → P)
        (u.straightened axes q) (T.tangentFromModel q v) at h
      rw [hR, mfderiv_id] at h
      exact h
    · exact h.trans (DFunLike.congr_fun
        (Diffeomorph.mfderivToContinuousLinearEquiv_coe
          (TiltedTorus.productRotation (fun d ↦ sphereHeightRotation (axes d) 1)) _) _).symm
  rw [hq, mixedStageCompatibleCoreSpatialVertical_eq_centreFrame]
  let L (p : P) (w : Fibre) : Ambient := dι p w
  exact (congrArg (L (u.map q)) hE).trans (congrArg (fun p ↦ L p (frame side s v)) hP.symm)

include stage in
private def mixedSideAxisModule (side : Bool) : Submodule ℝ (D → Fin 3 → ℝ) :=
  if side then mixedStageCompatibleAxisModule stage else graphCompatibleAxisModule G φ .vertex

private theorem mixedStageBoundaryTangent_iff (side : Bool) (x : P)
    (hx : x ∈ (mixedStageBoundaryBrane G φ stage side).support) (v : TangentSpace Iₛ x) :
    (mixedStageBoundaryBrane G φ stage side).TangentAt x v ↔
      ∃ a : mixedSideAxisModule G φ (stage := stage) side,
        graphAxisAmbientVelocity (sphereProductInclusion D x) a = dι x v := by
  cases side
  · exact graphTangentAt_iff_exists_compatible_axis G φ .vertex x hx v
  · exact mixedStageTangentAt_iff_exists_compatible_axis stage x hx v

private def mixedStageCompatibleCoreSpatialTraceLinear (side : Bool) (s : ℝ) :
    mixedSideAxisModule G φ (stage := stage) side →ₗ[ℝ] Fibre :=
  let a := (χ (s, mixedStageCompatibleCoreSpatialTraceTime side), 0)
  (mixedStageCompatibleCoreSpatialRead G φ axes u a).toLinearMap.comp
    ((graphAxisAmbientVelocity (F a)).comp (mixedSideAxisModule G φ (stage := stage) side).subtype)

private theorem mixedStageCompatibleCoreSpatialTraceLinear_range (side : Bool) (s : ℝ) :
    LinearMap.range (mixedStageCompatibleCoreSpatialTraceLinear G φ axes u T side s) = planes side s := by
  let a := (χ (s, mixedStageCompatibleCoreSpatialTraceTime side), (0 : Fibre))
  let y := point side s
  let e := frame side s
  let D₀ := mixedStageCompatibleCoreSpatialTraceLinear G φ axes u T side s
  have hB := mixedStageCompatibleCoreSpatialEdgePoint_support G φ axes u side s
  have hR (v : Fibre) : mixedStageCompatibleCoreSpatialRead G φ axes u a (dι y (e v)) = v := by
    change mixedStageCompatibleCoreSpatialRead G φ axes u (χ (s, mixedStageCompatibleCoreSpatialTraceTime side), 0)
      (dι y (e v)) = v
    rw [← mixedStageCompatibleCoreSpatialVertical_eq_edgeFrame G φ axes u T side s v]
    exact mixedStageCompatibleCoreSpatialRead_apply G φ axes u _ (mixedStageCompatibleCoreSpatialEdgeFeature_mem_domain G φ axes u T side s) v
  have hApply (η : mixedSideAxisModule G φ (stage := stage) side) :
      D₀ η = mixedStageCompatibleCoreSpatialRead G φ axes u a (graphAxisAmbientVelocity (sphereProductInclusion D y) η.val) := by
    change mixedStageCompatibleCoreSpatialRead G φ axes u a (graphAxisAmbientVelocity (F a) η.val) = _
    rw [mixedStageCompatibleCoreSpatialEdgeFeature_eq_inclusion G φ axes u T side s]
  ext v
  rw [mixedStageCompatibleCoreSpatialPlanes_mem G φ axes u T side s]
  change (∃ η, D₀ η = v) ↔ (mixedStageBoundaryBrane G φ stage side).TangentAt y (e v)
  rw [mixedStageBoundaryTangent_iff G φ side y hB]
  constructor
  · rintro ⟨η, rfl⟩
    let b : Ambient := fun d ↦ toLp 2 (η.val d)
    let v₀ := (σ).hamiltonianVectorField (sphereProductHeight b) y
    refine ⟨η, ?_⟩
    have hη : graphAxisAmbientVelocity (sphereProductInclusion D y) η.val = dι y v₀ :=
      (graphAxisAmbientVelocity_eq_heightField _ _).trans (spatialAmbientHeightField_eq D b y)
    have hD₀ : D₀ η = e.symm v₀ := by
      rw [hApply, hη]
      exact (congrArg (fun z ↦ mixedStageCompatibleCoreSpatialRead G φ axes u a (dι y z))
        (e.apply_symm_apply v₀)).symm.trans (hR _)
    rw [hD₀, e.apply_symm_apply]
    exact hη
  · rintro ⟨η, hη⟩
    refine ⟨η, ?_⟩
    rw [hApply, show graphAxisAmbientVelocity (sphereProductInclusion D y) η.val =
      dι y (e v) from hη]
    exact hR v

/-- A smooth finite family spanning the exact moving native trace plane
along the entire corresponding edge. -/
theorem exists_mixedStageCompatibleCoreSpatialTraceSpan (side : Bool) :
    ∃ (n : ℕ) (v : Fin n → ℝ → Fibre),
      (∀ i, ContDiff ℝ ∞ (v i)) ∧ ∀ s, Submodule.span ℝ (range fun i ↦ v i s) = planes side s := by
  classical
  let A := mixedSideAxisModule G φ (stage := stage) side
  let b := Module.finBasis ℝ A
  let a (s : ℝ) := (χ (s, mixedStageCompatibleCoreSpatialTraceTime side), (0 : Fibre))
  let v i s := mixedStageCompatibleCoreSpatialTraceLinear G φ axes u T side s (b i)
  refine ⟨finrank ℝ A, v, ?_, ?_⟩
  · intro i
    let t := mixedStageCompatibleCoreSpatialTraceTime side
    have hside : ∀ s : ℝ, (s, t) ∈ closedStrip := by
      intro s
      cases side <;> simp [closedStrip, t, mixedStageCompatibleCoreSpatialTraceTime]
    have hχ : ContDiff ℝ ∞ (fun s : ℝ ↦ χ (s, t)) :=
      contDiffOn_univ.1 ((contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes u T).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn (fun s _ ↦ hside s))
    have hA : ContDiff ℝ ∞ a := hχ.prodMk contDiff_const
    have hA' : MapsTo a univ dom :=
      fun s _ ↦ mixedStageCompatibleCoreSpatialEdgeFeature_mem_domain G φ axes u T side s
    have hread := (contDiffOn_mixedStageCompatibleCoreSpatialRead G φ axes u).comp hA.contDiffOn hA'
    let c : Ambient := fun d ↦ toLp 2 ((b i).val d)
    have hval : ContDiff ℝ ∞ (fun s : ℝ ↦ spatialAmbientHeightField D c (F (a s))) :=
      (spatialAmbientHeightField D c).contDiff.comp ((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes u).comp hA)
    apply contDiffOn_univ.1
    refine (hread.clm_apply hval.contDiffOn).congr ?_
    intro s _
    change mixedStageCompatibleCoreSpatialRead G φ axes u (a s) (graphAxisAmbientVelocity (F (a s)) (b i).val) =
      mixedStageCompatibleCoreSpatialRead G φ axes u (a s) (spatialAmbientHeightField D c (F (a s)))
    rw [graphAxisAmbientVelocity_eq_heightField]
  · intro s
    let D₀ := mixedStageCompatibleCoreSpatialTraceLinear G φ axes u T side s
    have h := congrArg (Submodule.map D₀) b.span_eq
    rw [Submodule.map_span, ← Set.range_comp', Submodule.map_top] at h
    exact h.trans (mixedStageCompatibleCoreSpatialTraceLinear_range G φ axes u T side s)

end JainFirst.Pairwise
