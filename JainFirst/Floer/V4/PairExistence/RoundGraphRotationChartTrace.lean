module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRotationChartTransition
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPlanes
public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedSymplecticPlanes
public import JainFirst.Floer.V4.PairExistence.StationaryRoundGraphAdaptedChart
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPlanes
import all JainFirst.Floer.V4.PairExistence.StationaryAdaptedSymplecticPlanes
import all JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.NativeInterface.V2.Data
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# The actual moving boundary planes in the normalized end chart

The lower edge is unchanged by the height time map. At the upper edge the
tangent of the reversed embedding is the image of the actual upper tangent
under the reverse differential. The simultaneous end chart reads both as
their prescribed constant planes.
-/

public noncomputable section

open Function Manifold Module Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "v" => heightGraphStripStraightenedMap G X Y φ u
local notation "A₀" => roundGraphHeightPairData G φ X Y
local notation "hσ" => (sphereProductForm_isSymplectic D)
local notation "L" k => V2.decoratedLabels G k
local notation "B" k => NativeInterface.V2.graphBranes G φ (V2.decoration k)
local notation "edgeTime" b => (ite (b = true) chordFinish chordStart)

/-- The true finite-feature frame sends the curved trace plane at either
side to its prescribed plane in the actual simultaneous end chart. -/
theorem roundGraphRotationChartTransition_maps_planes
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞)
    {Q₀ Q₁ : Submodule ℝ Fibre}
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage (L X) Q₀)
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow A₀ 0 1 ⁻¹' L Y) Q₁)
    (side : Bool) (s : ℝ) (hψ : v (stripParameter s, edgeTime side) ∈ ψ.source) :
    let q : Square := (stripParameter s, edgeTime side)
    let A := roundGraphRotationChartTransition G φ u ψ (roundGraphRotationChartParameter G φ u T q)
    (roundGraphSpatialPlanes G φ u T side s).map A.toLinearMap = if side then Q₁ else Q₀ := by
  let q : Square := (stripParameter s, edgeTime side)
  let t : ℝ := q.2
  let x := v q
  let B₁ := B (if side then Y else X)
  let Q := if side then Q₁ else Q₀
  let y := chordFlow A₀ 0 t x
  let e : Fibre ≃L[ℝ] Fibre := chordFlowTangentTransport A₀ (hσ).isNondegenerate x t
  let E₀ : Fibre ≃L[ℝ] Fibre := T.tangentFromModel q
  let C : Fibre ≃L[ℝ] Fibre := partialChartFrame ψ x hψ
  let i : B₁.carrier → P := chordFlow A₀ t 0 ∘ B₁.embedding
  have hPoint : roundGraphSpatialEdgePoint G φ u side s = y := by
    cases side
    · change v (stripParameter s, chordStart) = chordFlow A₀ 0 0 (v (stripParameter s, chordStart))
      rw [chordFlow_self]
    · change TiltedTorus.productRotation (graphHeightUpperRotation G φ X Y)
        (v (stripParameter s, chordFinish)) = chordFlow A₀ 0 1 (v (stripParameter s, chordFinish))
      rw [roundGraphHeight_timeOne_eq_productRotation G φ X Y]
  have hFrame (a : Fibre) : (roundGraphSpatialEdgeFrame G φ u T side s a : Fibre) = e (E₀ a) := by
    have h := chordFlowTangentTransport_apply A₀ (hσ).isNondegenerate x t (E₀ a)
    change e (E₀ a) = (mfderiv Iₛ Iₛ (chordFlow A₀ 0 t) x (E₀ a) : Fibre) at h
    rw [h]
    cases side
    · have he : (chordFlow A₀ 0 0 : P → P) = id := funext (chordFlow_self A₀ 0)
      change (T.tangentFromModel q a : Fibre) = mfderiv Iₛ Iₛ (chordFlow A₀ 0 0) x (E₀ a)
      rw [he, mfderiv_id]
      rfl
    · change ((TiltedTorus.productRotation (graphHeightUpperRotation G φ X Y)).mfderivToContinuousLinearEquiv
        (by simp) x (E₀ a) : Fibre) = mfderiv Iₛ Iₛ (chordFlow A₀ 0 1) x (E₀ a)
      rw [roundGraphHeight_timeOne_eq_productRotation G φ X Y]
      exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _) _
  have hy : y ∈ B₁.support := hPoint ▸ roundGraphSpatialEdgePoint_support G φ u side s
  have hB₁ := JainFirst.Floer.V4.graphBranes_valid G φ (V2.decoration (if side then Y else X))
  let : IsManifold B₁.model ∞ B₁.carrier := hB₁.1
  let : B₁.model.Boundaryless := by
    change (graphBranes G φ (V2.decoration (if side then Y else X))).model.Boundaryless
    generalize V2.decoration (if side then Y else X) = k
    cases k <;> dsimp [graphBranes] <;> infer_instance
  obtain ⟨b, hb⟩ : y ∈ range B₁.embedding := hy
  have hbx : i b = x := by
    change chordFlow A₀ t 0 (B₁.embedding b) = x
    rw [hb]
    exact (chordFlow_trans A₀ (hσ).isNondegenerate 0 t 0 x).trans (chordFlow_self A₀ 0 x)
  have hi := chordFlowReverse_lagrangianEmbedding A₀ hσ hB₁.2.1 t
  have hImg : ψ.toOpenPartialHomeomorph.IsImage (range i) Q := by
    cases side
    · have he : i = B₁.embedding := by
        funext b
        exact chordFlow_self A₀ 0 (B₁.embedding b)
      rw [he]
      change ψ.toOpenPartialHomeomorph.IsImage B₁.support Q₀
      rw [show B₁.support = L X from graphBranes_support G φ (V2.decoration X)]
      exact h₀
    · have he : range i = chordFlow A₀ 0 1 ⁻¹' range B₁.embedding :=
        chordFlowReverse_range A₀ hσ B₁.embedding
      rw [he]
      change ψ.toOpenPartialHomeomorph.IsImage (chordFlow A₀ 0 1 ⁻¹' B₁.support) Q₁
      rw [show B₁.support = L Y from graphBranes_support G φ (V2.decoration Y)]
      exact h₁
  have hbψ : i b ∈ ψ.source := hbx.symm ▸ hψ
  have hChart : (mfderiv B₁.model Iₛ i b).range.map C.toLinearMap = Q := by
    have hh := adaptedChart_frame_tangent hi.isSmoothEmbedding hbψ hImg
    erw [partialChartFrame_eq_of_eq ψ hbψ hψ hbx] at hh
    exact hh
  have hReverse : (mfderiv B₁.model Iₛ i b).range =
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
  have hP (a : Fibre) : a ∈ roundGraphSpatialPlanes G φ u T side s ↔
      e (E₀ a) ∈ B₁.tangent b := by
    have h := roundGraphSpatialPlanes_mem G φ u T side s a
    let pred (p : P) (a : Fibre) := B₁.TangentAt p a
    change _ ↔ pred (roundGraphSpatialEdgePoint G φ u side s) (roundGraphSpatialEdgeFrame G φ u T side s a) at h
    have h' := iff_of_eq (congrArg₂ pred hPoint (hFrame a))
    exact h.trans (h'.trans (tangentAt_iff_mem_tangent B₁ hB₁.2.1.isSmoothEmbedding.isEmbedding.injective b hb _))
  have hP' : (roundGraphSpatialPlanes G φ u T side s).map E₀.toLinearMap =
      (B₁.tangent b).map e.symm.toLinearMap := by
    ext a
    rw [Submodule.mem_map_equiv, Submodule.mem_map_equiv]
    change E₀.symm a ∈ roundGraphSpatialPlanes G φ u T side s ↔ e a ∈ B₁.tangent b
    rw [hP, E₀.apply_symm_apply]
  have hCLM : roundGraphRotationChartTransition G φ u ψ (roundGraphRotationChartParameter G φ u T q) =
      C.toContinuousLinearMap.comp E₀.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun a ↦ roundGraphRotationChartTransition_eq G φ u T ψ q hψ a
  change _ = Q
  rw [hCLM, ContinuousLinearMap.toLinearMap_comp, Submodule.map_comp]
  change ((roundGraphSpatialPlanes G φ u T side s).map E₀.toLinearMap).map C.toLinearMap = Q
  rw [hP', ← hReverse]
  exact hChart

end JainFirst.Floer.V4

