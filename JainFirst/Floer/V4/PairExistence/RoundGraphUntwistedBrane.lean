module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPlanes
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPlanes
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.NativeInterface.V2.Application

/-! The prescribed moving graph planes are the actual tangent images of the straightened oriented branes. -/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (X Y : Option V2.Label)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "A" => roundGraphHeightPairData G φ X Y
local notation "hσ" => (sphereProductForm_isSymplectic D)
local notation "k" b:max => (V2.decoration (ite (b = true) Y X))
local notation "B" b:max => (graphBranes G φ (k b))
local notation "edgeTime" b => (ite (b = true) chordFinish chordStart : ChordInterval)

/-- The lower graph embedding and the reverse height-flow upper embedding in
one common, untwisted product of spheres. -/
@[expose] def roundGraphUntwistedBraneEmbedding (side : Bool) : (B side).carrier → P :=
  chordFlow A (edgeTime side : ℝ) 0 ∘ (B side).embedding

theorem roundGraphUntwistedBraneEmbedding_false :
    roundGraphUntwistedBraneEmbedding G φ X Y false =
      (graphBranes G φ (V2.decoration X)).embedding := by
  funext p
  exact chordFlow_self A 0 _

theorem roundGraphUntwistedBraneEmbedding_lagrangian (side : Bool) :
    (hσ).isNondegenerate.IsLagrangianEmbedding (B side).model
      (roundGraphUntwistedBraneEmbedding G φ X Y side) :=
  chordFlowReverse_lagrangianEmbedding A hσ (graphBranes_valid G φ (k side)).2.1 (edgeTime side : ℝ)

variable (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "v" => heightGraphStripStraightenedMap G X Y φ u
local notation "F" b:max => roundGraphUntwistedBraneEmbedding G φ X Y b

/-- Every point of either compactified edge is on the actual straightened
brane, including both asymptotic chord points. -/
theorem roundGraphUntwistedBraneEmbedding_edge_mem_range (side : Bool) (r : ChordInterval) :
    v (r, edgeTime side) ∈ range (F side) := by
  have hp : u.map (r, edgeTime side) ∈ (B side).support := by
    cases side
    · rw [graphBranes_support]
      exact u.atLower r
    · rw [graphBranes_support]
      exact u.atUpper r
  obtain ⟨p, hp⟩ : u.map (r, edgeTime side) ∈ range (B side).embedding := hp
  exact ⟨p, congrArg (chordFlow A (edgeTime side : ℝ) 0) hp⟩

/-- Along the whole physical strip interior in the longitudinal coordinate,
the rotation sends the specified native plane onto the untwisted brane tangent. -/
theorem roundGraphSpatialPlanes_map_tangentFromModel (side : Bool) (s : ℝ)
    (p : (B side).carrier) (hp : (F side) p = v (stripParameter s, edgeTime side)) :
    (roundGraphSpatialPlanes G φ u T side s).map
      (T.tangentFromModel (stripParameter s, edgeTime side)).toLinearMap =
    (mfderiv (B side).model Iₛ (F side) p).range := by
  let q : Square := (stripParameter s, edgeTime side)
  let t : ℝ := q.2
  let x := v q
  let y := chordFlow A 0 t x
  let e : Fibre ≃L[ℝ] Fibre := chordFlowTangentTransport A (hσ).isNondegenerate x t
  let E₀ : Fibre ≃L[ℝ] Fibre := T.tangentFromModel q
  let L := B side
  have hPoint : roundGraphSpatialEdgePoint G φ u side s = y := by
    cases side
    · change v (stripParameter s, chordStart) = chordFlow A 0 0 (v (stripParameter s, chordStart))
      rw [chordFlow_self]
    · change TiltedTorus.productRotation (graphHeightUpperRotation G φ X Y)
        (v (stripParameter s, chordFinish)) = chordFlow A 0 1 (v (stripParameter s, chordFinish))
      rw [roundGraphHeight_timeOne_eq_productRotation G φ X Y]
  have hFrame (a : Fibre) : (roundGraphSpatialEdgeFrame G φ u T side s a : Fibre) = e (E₀ a) := by
    have h := chordFlowTangentTransport_apply A (hσ).isNondegenerate x t (E₀ a)
    change e (E₀ a) = (mfderiv Iₛ Iₛ (chordFlow A 0 t) x (E₀ a) : Fibre) at h
    rw [h]
    cases side
    · have he : (chordFlow A 0 0 : P → P) = id := funext (chordFlow_self A 0)
      change (T.tangentFromModel q a : Fibre) = mfderiv Iₛ Iₛ (chordFlow A 0 0) x (E₀ a)
      rw [he, mfderiv_id]
      rfl
    · change ((TiltedTorus.productRotation (graphHeightUpperRotation G φ X Y)).mfderivToContinuousLinearEquiv
        (by simp) x (E₀ a) : Fibre) = mfderiv Iₛ Iₛ (chordFlow A 0 1) x (E₀ a)
      rw [roundGraphHeight_timeOne_eq_productRotation G φ X Y]
      exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _) _
  have hp₁ : L.embedding p = y := by
    have hh := congrArg (chordFlow A 0 t) hp
    change chordFlow A 0 t (chordFlow A t 0 (L.embedding p)) = y at hh
    rw [chordFlow_trans A (hσ).isNondegenerate, chordFlow_self] at hh
    exact hh
  have hL := JainFirst.Floer.V4.graphBranes_valid G φ (k side)
  have hReverse : (mfderiv L.model Iₛ (F side) p).range = (L.tangent p).map e.symm.toLinearMap := by
    have hFlow : ContMDiff Iₛ Iₛ ∞ (chordFlow A t 0) :=
      (chordFlow_contMDiff A (hσ).isNondegenerate).comp
        ((contMDiff_const (c := (t, (0 : ℝ)))).prodMk contMDiff_id)
    have hpD : MDifferentiableAt L.model Iₛ L.embedding p :=
      (hL.2.1.isImmersion.contMDiff p).mdifferentiableAt (by simp)
    have heD : (mfderiv Iₛ Iₛ (chordFlow A t 0) (L.embedding p) : Fibre →L[ℝ] Fibre) =
        e.symm.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro a
      have h := chordFlowTangentTransport_symm_apply A (hσ).isNondegenerate x t a
      exact (congrArg (fun z : P ↦ (mfderiv Iₛ Iₛ (chordFlow A t 0) z a : Fibre)) hp₁).trans h.symm
    change (mfderiv L.model Iₛ (chordFlow A t 0 ∘ L.embedding) p).range = _
    rw [mfderiv_comp p (hFlow.mdifferentiableAt (by simp)) hpD, heD,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
    rfl
  have hP (a : Fibre) : a ∈ roundGraphSpatialPlanes G φ u T side s ↔ e (E₀ a) ∈ L.tangent p := by
    have h := roundGraphSpatialPlanes_mem G φ u T side s a
    let pred (z : P) (b : Fibre) := L.TangentAt z b
    change _ ↔ pred (roundGraphSpatialEdgePoint G φ u side s) (roundGraphSpatialEdgeFrame G φ u T side s a) at h
    have h' := iff_of_eq (congrArg₂ pred hPoint (hFrame a))
    exact h.trans (h'.trans (tangentAt_iff_mem_tangent L hL.2.1.isEmbedding.injective p hp₁ _))
  change (roundGraphSpatialPlanes G φ u T side s).map E₀.toLinearMap = _
  rw [hReverse]
  ext a
  rw [Submodule.mem_map_equiv, Submodule.mem_map_equiv]
  change E₀.symm a ∈ roundGraphSpatialPlanes G φ u T side s ↔ e a ∈ L.tangent p
  rw [hP, E₀.apply_symm_apply]

end JainFirst.Floer.V4

