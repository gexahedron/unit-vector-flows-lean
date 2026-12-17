module

public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightChordDegree
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightChordDegree
public import JainFirst.Floer.V4.PairExistence.StripCompactBraneFrame
public import JainFirst.Floer.V4.PairExistence.RoundGraphUntwistedBrane
public import JainFirst.Floer.V4.PairExistence.RoundGraphUntwistedFrameRaw
public import JainFirst.Native.StripAnalysis.StripFrameDeterminantComparison
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import Mathlib.Analysis.Convex.Contractible
import all JainFirst.Native.SliceStationaryStrips

/-! The real changes from the actual global frame to intrinsic graph-brane orientations have constant sign on each compactified side. -/

public noncomputable section

open Bundle Function Manifold Module Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (denseRange_stripParameter)

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1800
set_option maxHeartbeats 8000000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "v" => heightGraphStripStraightenedMap G X Y φ u
local notation "k" b:max => (V2.decoration (ite (b = true) Y X))
local notation "B" b:max => (graphBranes G φ (k b))
local notation "F" b:max => (roundGraphUntwistedBraneEmbedding G φ X Y b)
local notation "edgeTime" b => (ite (b = true) chordFinish chordStart : ChordInterval)
local notation "H" n:max => (EuclideanSpace ℂ (Fin n))
local notation "R" n:max => ((Fin n → ℝ))

/-- A continuous frame of the exact moving graph plane differs from an
intrinsic oriented brane frame by a real change of fixed sign through both
compactified ends. The equality uses the same physical rotation `T`. -/
theorem exists_roundGraphSpatial_boundaryFrameChange {n : ℕ}
    (hCard : n + 1 = Fintype.card D) (e : Fibre ≃L[ℝ] H (n + 1)) (side : Bool)
    (C : C(ChordInterval, R (n + 1) →L[ℝ] H (n + 1))) (hCi : ∀ t, Injective (C t))
    (hCP : ∀ s, (C (stripParameter s)).range = (roundGraphSpatialPlanes G φ u T side s).map e.toLinearMap) :
    ∃ (p : C(ChordInterval, (B side).carrier))
      (β : ∀ t, Basis (Fin (n + 1)) ℝ (TangentSpace (B side).model (p t)))
      (M : ChordInterval → (R (n + 1) ≃ₗ[ℝ] R (n + 1))),
      (∀ t, (F side) (p t) = v (t, edgeTime side)) ∧
      (∀ t, (β t).orientation = Orientation.reindex ℝ _ (finCongr hCard.symm)
        (graphBraneChordFibreOrientation G φ (k side) (p t))) ∧
      (∀ t a, (show Fibre from T.tangentFromModel (t, edgeTime side) (e.symm (C t a))) =
        (mfderiv (B side).model Iₛ (F side) (p t)) ((β t).equivFun.symm (M t a))) ∧
      0 < LinearMap.det (M chordStart).toLinearMap * LinearMap.det (M chordFinish).toLinearMap := by
  let L := B side
  let U := F side
  let r : Fin (Fintype.card D) ≃ Fin (n + 1) := finCongr hCard.symm
  let : IsManifold L.model ∞ L.carrier := (JainFirst.Floer.V4.graphBranes_valid G φ (k side)).1
  let : IsManifold L.model 1 L.carrier := IsManifold.of_le (n := ∞) (by simp)
  let o := (graphBraneChordOrientation G φ (k side)).reindex r
  let q (t : ChordInterval) : Square := (t, edgeTime side)
  let w : C(ChordInterval, D → UnitSphere) := (v).comp ⟨q, continuous_id.prodMk continuous_const⟩
  let j := sphereProductInclusion D
  have hLag := roundGraphUntwistedBraneEmbedding_lagrangian G φ X Y side
  have hU : ContMDiff L.model Iₛ ∞ U := hLag.isImmersion.contMDiff
  have hj : ContMDiff Iₛ 𝓘(ℝ, Ambient) ∞ j := sphereProductInclusion_contMDiff D
  obtain ⟨p, β, hp, hβ, hCont⟩ := exists_oriented_compact_stripBraneFrame o U hLag.isEmbedding j
    ((hj.comp hU).of_le (by simp)) w
    (fun t ↦ roundGraphUntwistedBraneEmbedding_edge_mem_range G φ X Y u side t)
  have hp₁ (t : ChordInterval) : U (p t) = v (q t) := hp t
  let A (t : ChordInterval) : R (n + 1) →L[ℝ] Ambient :=
    (mfderiv L.model 𝓘(ℝ, Ambient) (j ∘ U) (p t)).comp
      (β t).equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let C₁ (t : ChordInterval) : R (n + 1) →L[ℝ] Ambient :=
    (roundGraphUntwistedFrameRaw G φ u T (q t)).comp (e.symm.toContinuousLinearMap.comp (C t))
  let Iraw (x : D → UnitSphere) : Fibre →L[ℝ] Ambient := mfderiv Iₛ 𝓘(ℝ, Ambient) j x
  let J (t : ChordInterval) := Iraw (v (q t))
  let F₁ (t : ChordInterval) : L.modelSpace →L[ℝ] Fibre := mfderiv L.model Iₛ U (p t)
  let β₁ (t : ChordInterval) : R (n + 1) →L[ℝ] L.modelSpace :=
    (β t).equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hD (t : ChordInterval) : A t = (J t).comp ((F₁ t).comp (β₁ t)) := by
    have he : Iraw (U (p t)) = J t := congrArg Iraw (hp₁ t)
    unfold A β₁ F₁
    rw [mfderiv_comp _ (hj.mdifferentiableAt (by simp)) (hU.mdifferentiableAt (by simp))]
    change (Iraw (U (p t))).comp ((F₁ t).comp (β₁ t)) = _
    rw [he]
  have hAi (t : ChordInterval) : Injective (A t) := by
    rw [hD]
    exact (injective_sphereProductInclusion_mfderiv (v (q t))).comp
      ((hLag.isImmersion.mfderiv_injective (by simp) (p t)).comp (β t).equivFun.symm.injective)
  have hCi₁ (t : ChordInterval) : Injective (C₁ t) :=
    (injective_roundGraphUntwistedFrameRaw G φ u T (q t)).comp (e.symm.injective.comp (hCi t))
  have hCont₁ : Continuous C₁ := ((continuous_roundGraphUntwistedFrameRaw G φ u T).comp
    (continuous_id.prodMk continuous_const)).clm_comp (continuous_const.clm_comp C.continuous)
  have hR₀ (t : ChordInterval) : (A t).range = (F₁ t).range.map (J t).toLinearMap := by
    have hβ₀ : (β₁ t).range = ⊤ := LinearMap.range_eq_top.mpr (β t).equivFun.symm.surjective
    rw [hD, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, hβ₀, Submodule.map_top]
  have hR₁ (s : ℝ) : (C₁ (stripParameter s)).range = (A (stripParameter s)).range := by
    let t := stripParameter s
    let TT : Fibre →L[ℝ] Fibre := (T.tangentFromModel (q t)).toContinuousLinearMap
    have hC₁ : C₁ t = (J t).comp (TT.comp (e.symm.toContinuousLinearMap.comp (C t))) := by
      ext a
      rfl
    have hId : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id :=
      LinearMap.ext e.symm_apply_apply
    have hPlane : ((C t).range).map e.symm.toLinearMap = roundGraphSpatialPlanes G φ u T side s := by
      rw [hCP s, ← Submodule.map_comp, hId, Submodule.map_id]
    have hTang : (roundGraphSpatialPlanes G φ u T side s).map TT.toLinearMap = (F₁ t).range :=
      roundGraphSpatialPlanes_map_tangentFromModel G φ X Y u T side s (p t) (hp₁ t)
    calc
      (C₁ t).range = (((C t).range.map e.symm.toLinearMap).map TT.toLinearMap).map (J t).toLinearMap := by
        rw [hC₁]
        simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
        have hEq : e.symm.toContinuousLinearMap.toLinearMap = e.symm.toLinearMap :=
          LinearMap.ext fun _ ↦ rfl
        exact congrArg (fun K : H (n + 1) →ₗ[ℝ] Fibre ↦
          (((C t).range.map K).map TT.toLinearMap).map (J t).toLinearMap) hEq
      _ = ((roundGraphSpatialPlanes G φ u T side s).map TT.toLinearMap).map (J t).toLinearMap :=
        congrArg (fun L : Submodule ℝ Fibre ↦ (L.map TT.toLinearMap).map (J t).toLinearMap) hPlane
      _ = (A t).range := (congrArg (fun L : Submodule ℝ Fibre ↦ L.map (J t).toLinearMap) hTang).trans (hR₀ t).symm
  have hDense : Dense (range stripParameter) := denseRange_stripParameter
  have hR (t : ChordInterval) : (C₁ t).range = (A t).range :=
    stripFrame_range_eq_of_dense hDense hCont hCont₁ hAi hCi₁
      (fun t ht ↦ by obtain ⟨s, rfl⟩ := ht; exact hR₁ s) t
  let M (t : ChordInterval) := stripFrameChange (A t) (C₁ t) (hAi t) (hCi₁ t) (hR t)
  have hM : Continuous fun t ↦ LinearMap.det (M t).toLinearMap :=
    continuous_det_stripFrameChange hCont hCont₁ hAi hCi₁ hR
  let : PreconnectedSpace ChordInterval := Subtype.preconnectedSpace (convex_Icc (0 : ℝ) 1).isPreconnected
  refine ⟨p, β, M, hp₁, ?_, ?_, mul_pos_of_continuous_ne_zero hM (fun t ↦ ?_) chordStart chordFinish⟩
  · intro t
    simpa only [o, TauCeti.Manifold.Orientation.orientationAt_reindex, graphBraneChordFibreOrientation] using hβ t
  · intro t a
    have h := stripFrameChange_apply (A t) (C₁ t) (hAi t) (hCi₁ t) (hR t) a
    change A t (M t a) = C₁ t a at h
    rw [hD] at h
    apply injective_sphereProductInclusion_mfderiv (v (q t))
    exact h.symm
  · rw [← LinearEquiv.coe_det]
    exact (LinearEquiv.det (M t)).ne_zero

end JainFirst.Floer.V4

