module

public import JainFirst.Pairwise.MixedStageCompatibleCoreRotationChartTransition
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes
import all JainFirst.Floer.V4.PairExistence.StationaryAdaptedSymplecticPlanes
import all JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes

/-! The exact actual normalized chord chart sends both mixed-stage moving
trace planes to its prescribed constant local planes. -/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (u.straightened axes))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "v" => u.straightened axes
local notation "A₀" => mixedStageRoundData axes
local notation "hσ" => (sphereProductForm_isSymplectic D)
local notation "edgeTime" b => (ite (b = true) chordFinish chordStart)

/-- The true finite-feature frame sends the curved trace plane at either
side to its prescribed plane in the actual simultaneous end chart. -/
theorem mixedStageCompatibleCoreRotationChartTransition_maps_planes
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞)
    {Q₀ Q₁ : Submodule ℝ Fibre}
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage G.vertexConstraint Q₀)
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow A₀ 0 1 ⁻¹' edgeStage stage) Q₁)
    (side : Bool) (s : ℝ) (hψ : v (stripParameter s, edgeTime side) ∈ ψ.source) :
    let q : Square := (stripParameter s, edgeTime side)
    let A := mixedStageCompatibleCoreRotationChartTransition G axes u ψ (mixedStageCompatibleCoreRotationChartParameter G axes u T q)
    (mixedStageCompatibleCoreSpatialPlanes G φ axes u T side s).map A.toLinearMap = if side then Q₁ else Q₀ := by
  let q : Square := (stripParameter s, edgeTime side)
  let t : ℝ := q.2
  let x := v q
  let B₁ := mixedStageBoundaryBrane G φ stage side
  let Q := if side then Q₁ else Q₀
  let y := chordFlow A₀ 0 t x
  let e : Fibre ≃L[ℝ] Fibre := chordFlowTangentTransport A₀ (hσ).isNondegenerate x t
  let E₀ : Fibre ≃L[ℝ] Fibre := T.tangentFromModel q
  let C : Fibre ≃L[ℝ] Fibre := partialChartFrame ψ x hψ
  let reverse : B₁.carrier → P := chordFlow A₀ t 0 ∘ B₁.embedding
  have hFlow : chordFlow A₀ 0 1 = TiltedTorus.productRotation (fun d ↦ sphereHeightRotation (axes d) 1) := by
    rw [chordFlow_eq_productRotation_of_height A₀ axes (by rfl), sub_zero]
  have hPoint : mixedStageCompatibleCoreSpatialEdgePoint G axes u side s = y := by
    cases side
    · change v (stripParameter s, chordStart) = chordFlow A₀ 0 0 (v (stripParameter s, chordStart))
      rw [chordFlow_self]
    · change TiltedTorus.productRotation (fun d ↦ sphereHeightRotation (axes d) 1)
        (v (stripParameter s, chordFinish)) = chordFlow A₀ 0 1 (v (stripParameter s, chordFinish))
      rw [hFlow]
  have hFrame (a : Fibre) : (mixedStageCompatibleCoreSpatialEdgeFrame G axes u T side s a : Fibre) = e (E₀ a) := by
    have h := chordFlowTangentTransport_apply A₀ (hσ).isNondegenerate x t (E₀ a)
    change e (E₀ a) = (mfderiv Iₛ Iₛ (chordFlow A₀ 0 t) x (E₀ a) : Fibre) at h
    rw [h]
    cases side
    · have he : (chordFlow A₀ 0 0 : P → P) = id := funext (chordFlow_self A₀ 0)
      change (T.tangentFromModel q a : Fibre) = mfderiv Iₛ Iₛ (chordFlow A₀ 0 0) x (E₀ a)
      rw [he, mfderiv_id]
      rfl
    · change ((TiltedTorus.productRotation (fun d ↦ sphereHeightRotation (axes d) 1)).mfderivToContinuousLinearEquiv
        (by simp) x (E₀ a) : Fibre) = mfderiv Iₛ Iₛ (chordFlow A₀ 0 1) x (E₀ a)
      rw [hFlow]
      exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _) _
  have hy : y ∈ B₁.support := hPoint ▸ mixedStageCompatibleCoreSpatialEdgePoint_support G φ axes u side s
  have hB₁ := mixedStageBoundaryBrane_valid G φ stage side
  let : IsManifold B₁.model ∞ B₁.carrier := hB₁.1
  let : B₁.model.Boundaryless := mixedStageBoundaryBrane_boundaryless G φ stage side
  obtain ⟨b, hb⟩ : y ∈ range B₁.embedding := hy
  have hbx : reverse b = x := by
    change chordFlow A₀ t 0 (B₁.embedding b) = x
    rw [hb]
    exact (chordFlow_trans A₀ (hσ).isNondegenerate 0 t 0 x).trans (chordFlow_self A₀ 0 x)
  have hi := chordFlowReverse_lagrangianEmbedding A₀ hσ hB₁.2.1 t
  have hImg : ψ.toOpenPartialHomeomorph.IsImage (range reverse) Q := by
    cases side
    · have he : reverse = B₁.embedding := by
        funext b
        exact chordFlow_self A₀ 0 (B₁.embedding b)
      rw [he]
      change ψ.toOpenPartialHomeomorph.IsImage B₁.support Q₀
      rw [show B₁.support = G.vertexConstraint from graphBranes_support G φ Floer.V2.Label.vertex]
      exact h₀
    · have he : range reverse = chordFlow A₀ 0 1 ⁻¹' range B₁.embedding :=
        chordFlowReverse_range A₀ hσ B₁.embedding
      rw [he]
      change ψ.toOpenPartialHomeomorph.IsImage (chordFlow A₀ 0 1 ⁻¹' B₁.support) Q₁
      rw [show B₁.support = edgeStage stage from nativeStageBrane_support stage]
      exact h₁
  have hbψ : reverse b ∈ ψ.source := hbx.symm ▸ hψ
  have hChart : (mfderiv B₁.model Iₛ reverse b).range.map C.toLinearMap = Q := by
    have hh := adaptedChart_frame_tangent hi.isSmoothEmbedding hbψ hImg
    erw [partialChartFrame_eq_of_eq ψ hbψ hψ hbx] at hh
    exact hh
  have hReverse : (mfderiv B₁.model Iₛ reverse b).range =
      (B₁.tangent b).map e.symm.toLinearMap := by
    have hFlow : ContMDiff Iₛ Iₛ ∞ (chordFlow A₀ t 0) :=
      (chordFlow_contMDiff A₀ (hσ).isNondegenerate).comp
        ((contMDiff_const (c := (t, (0 : ℝ)))).prodMk contMDiff_id)
    have hbDiff : MDifferentiableAt B₁.model Iₛ B₁.embedding b :=
      (hB₁.2.1.isSmoothEmbedding.isImmersion.contMDiff b).mdifferentiableAt (by simp)
    have heD : (mfderiv Iₛ Iₛ (chordFlow A₀ t 0) (B₁.embedding b) : Fibre →L[ℝ] Fibre) =
        e.symm.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro a
      have h := chordFlowTangentTransport_symm_apply A₀ (hσ).isNondegenerate x t a
      exact (congrArg (fun q : P ↦ (mfderiv Iₛ Iₛ (chordFlow A₀ t 0) q a : Fibre)) hb).trans h.symm
    change (mfderiv B₁.model Iₛ (chordFlow A₀ t 0 ∘ B₁.embedding) b).range = _
    rw [mfderiv_comp b (hFlow.mdifferentiableAt (by simp)) hbDiff, heD,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
    rfl
  have hP (a : Fibre) : a ∈ mixedStageCompatibleCoreSpatialPlanes G φ axes u T side s ↔
      e (E₀ a) ∈ B₁.tangent b := by
    have h := mixedStageCompatibleCoreSpatialPlanes_mem G φ axes u T side s a
    let pred (p : P) (a : Fibre) := B₁.TangentAt p a
    change _ ↔ pred (mixedStageCompatibleCoreSpatialEdgePoint G axes u side s) (mixedStageCompatibleCoreSpatialEdgeFrame G axes u T side s a) at h
    have h' := iff_of_eq (congrArg₂ pred hPoint (hFrame a))
    exact h.trans (h'.trans (tangentAt_iff_mem_tangent B₁ hB₁.2.1.isSmoothEmbedding.isEmbedding.injective b hb _))
  have hP' : (mixedStageCompatibleCoreSpatialPlanes G φ axes u T side s).map E₀.toLinearMap =
      (B₁.tangent b).map e.symm.toLinearMap := by
    ext a
    rw [Submodule.mem_map_equiv, Submodule.mem_map_equiv]
    change E₀.symm a ∈ mixedStageCompatibleCoreSpatialPlanes G φ axes u T side s ↔ e a ∈ B₁.tangent b
    rw [hP, E₀.apply_symm_apply]
  have hCLM : mixedStageCompatibleCoreRotationChartTransition G axes u ψ (mixedStageCompatibleCoreRotationChartParameter G axes u T q) =
      C.toContinuousLinearMap.comp E₀.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun a ↦ mixedStageCompatibleCoreRotationChartTransition_eq G axes u T ψ q hψ a
  change _ = Q
  rw [hCLM, ContinuousLinearMap.toLinearMap_comp, Submodule.map_comp]
  change ((mixedStageCompatibleCoreSpatialPlanes G φ axes u T side s).map E₀.toLinearMap).map C.toLinearMap = Q
  rw [hP', ← hReverse]
  exact hChart

end JainFirst.Pairwise
