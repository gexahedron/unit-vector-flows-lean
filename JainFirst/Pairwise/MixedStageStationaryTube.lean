module

public import JainFirst.Pairwise.MixedStageStationaryCharts
public import JainFirst.Floer.V4.PairExistence.StationaryStripFrameBounds
public import JainFirst.Floer.V4.PairExistence.StationaryChordFlowTangents
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Native.SliceStationaryStrips
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Ends

import all JainFirst.NativeInterface.V2.Application

import all JainFirst.Pairwise.StageBraneGeometry

/-!
# Actual growing full-state tubes at proper-stage chords

The Hamiltonian tube flows the simultaneous chart of the literal two
supports. Its zero is the genuine stationary strip, and its moving frame
has the exact lower and upper brane tangent images on every smooth core.
-/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold ZeroAtInfty

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "Eₛ" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Mₛ" => (D → UnitSphere)
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "hω" => sphereProductForm_isSymplectic D
local notation "planes" Q₀:max Q₁:max => (fun (side : Bool) (_ : ℝ) ↦ ite (side = true) Q₁ Q₀)

omit [Fintype V] [DecidableEq E] in
private theorem stationary_mixedStage_compactMap {P : StripData (I := Iₛ) σ} {stage : Finset E}
    {g o : mixedStageChord G P stage} (u : Floer.Strip P g o) (hu : ¬u.Nonstationary)
    (s t : ChordInterval) : u.map (s, t) = g.val t := by
  have hEq : (fun s : ChordInterval ↦ u.map (s, t)) = fun _ ↦ g.val t := by
    apply Native.Slice.Block.denseRange_stripParameter.equalizer
      (u.map.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
    funext a
    have h := u.stripMap_eq_chord_of_not_nonstationary hu false (a, (t : ℝ))
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem _ t.property
    change u.map (stripParameter a, chordParameter (t : ℝ)) =
      g.val (chordParameter (t : ℝ)) at h
    simpa only [ht, Function.comp_apply, id_eq] using h
  exact congrFun hEq s

/-- Geometric stationary-tube data on every literal intermediate-stage chord,
on the actual growing completion and with its genuine brane tangent planes. -/
theorem exists_mixedStage_stationaryStripTube_of_chart {P : StripData (I := Iₛ) σ} {stage : Finset E}
    (hnd : NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
      P (hω).isNondegenerate (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow P 0))
    (g : mixedStageChord G P stage)
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Eₛ) Mₛ Eₛ ∞) (hx : g.val chordStart ∈ ψ.source)
    (Q₀ Q₁ : Submodule ℝ Eₛ) (h0 : ψ (g.val chordStart) = 0)
    (hFrame : partialChartFrame ψ (g.val chordStart) hx =
      tangentSpaceCastModel Iₛ (g.val chordStart))
    (hL₀ : ψ.toOpenPartialHomeomorph.IsImage G.vertexConstraint Q₀)
    (hL₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow P 0 1 ⁻¹' edgeStage stage) Q₁)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ T : StripValueTube Iₛ (M := Mₛ) δ (planes Q₀ Q₁),
      ∃ hball : closedBall (0 : Eₛ) T.radius ⊆ ψ.target,
      ψ (g.val chordStart) = 0 ∧
      partialChartFrame ψ (g.val chordStart) hx =
        tangentSpaceCastModel Iₛ (g.val chordStart) ∧
      ψ.toOpenPartialHomeomorph.IsImage G.vertexConstraint Q₀ ∧
      ψ.toOpenPartialHomeomorph.IsImage (chordFlow P 0 1 ⁻¹' edgeStage stage) Q₁ ∧
      T.tube = chordFlowChartTube P ψ ∧
      (∀ τ : ℝ, ∀ (q : Eₛ) (hq : q ∈ ball (0 : Eₛ) T.radius),
        (T.tube_frame τ q hq : Eₛ ≃L[ℝ] Eₛ) =
          chordFlowChartTubeFrame P (hω).isNondegenerate ψ τ q
            (hball (ball_subset_closedBall hq))) ∧
      (∀ b ∈ T.region, ∀ s v,
        (T.frame b (s, 0) v ∈ Q₀ ↔ (B₀).TangentAt (stripMap (T.map b) (s, 0)) v) ∧
        (T.frame b (s, 1) v ∈ Q₁ ↔ (nativeStageBrane stage).TangentAt (stripMap (T.map b) (s, 1)) v)) ∧
      (∀ o : mixedStageChord G P stage, ∀ u : Floer.Strip P g o, ¬u.Nonstationary → T.map 0 = u.map) ∧
      ∃ bound : ℝ, 0 < bound ∧ ∀ b ∈ T.region, ∀ w ∈ closedStrip, ∀ v,
        ‖T.frame b w v‖ ≤ bound * ‖tangentSpaceCastModel Iₛ (stripMap (T.map b) w) v‖ ∧
        ‖tangentSpaceCastModel Iₛ (stripMap (T.map b) w) v‖ ≤ bound * ‖T.frame b w v‖ := by
  obtain ⟨r, hr, hball⟩ := exists_chartTubeRadius ψ hx h0
  obtain ⟨R, hR, hBoundary⟩ :=
    exists_growingStrip_vanishingRepresentative δ hδ (planes Q₀ Q₁)
  let hOpen : ball (0 : Eₛ) r ⊆ ψ.target := ball_subset_closedBall.trans hball
  let T := stripValueTubeOfChordFlowChart P (hω).isNondegenerate ψ hr hOpen R hR
  refine ⟨T, hball, h0, hFrame, hL₀, hL₁, rfl, (fun _ _ _ ↦ rfl), ?_, ?_, ?_⟩
  · intro b hb s v
    let : (B₀).model.Boundaryless := by
      change (Iᵥ).Boundaryless
      infer_instance
    let : (nativeStageBrane stage).model.Boundaryless := by
      change (nativeStageModel stage).Boundaryless
      infer_instance
    have hAt (w : ℝ × ℝ) (hw : w ∈ closedStrip) :
        stripMap (T.map b) w = chordFlowChartTube P ψ (w.2, T.value b ⟨w, hw⟩) :=
      T.stripMap_eq_tube hb hw
    have hAtFrame (w : ℝ × ℝ) (hw : w ∈ closedStrip) :
        (T.frame b w : Eₛ ≃L[ℝ] Eₛ) =
          chordFlowChartTubeFrame P (hω).isNondegenerate ψ w.2
            (T.value b ⟨w, hw⟩) (hOpen (T.value_ball hb ⟨w, hw⟩)) :=
      T.frame_eq_tubeFrame hb hw
    have h₀ : (s, (0 : ℝ)) ∈ closedStrip := by simp [closedStrip]
    have h₁ : (s, (1 : ℝ)) ∈ closedStrip := by simp [closedStrip]
    have hL₀' : ψ.toOpenPartialHomeomorph.IsImage (B₀).support Q₀ := by
      rw [graphBranes_support]
      exact hL₀
    have hL₁' : ψ.toOpenPartialHomeomorph.IsImage (chordFlow P 0 1 ⁻¹' (nativeStageBrane stage).support)
        Q₁ := by
      rw [nativeStageBrane_support]
      exact hL₁
    constructor
    · have hq : T.value b ⟨(s, 0), h₀⟩ ∈ Q₀ := hBoundary b false s
      have h := chordFlowChartTubeFrame_lower_mem_tangentAt P hω (B₀) ψ Q₀
        hnd.1.isSmoothEmbedding hL₀' (hOpen (T.value_ball hb ⟨(s, 0), h₀⟩)) hq
        (show Eₛ from v)
      exact (congrArg (fun e : Eₛ ≃L[ℝ] Eₛ ↦ e v ∈ Q₀) (hAtFrame (s, 0) h₀)).to_iff.trans
        (h.trans (congrArg (fun z : Mₛ ↦ (B₀).TangentAt z (show Eₛ from v))
          (hAt (s, 0) h₀).symm).to_iff)
    · have hq : T.value b ⟨(s, 1), h₁⟩ ∈ Q₁ := hBoundary b true s
      have h := chordFlowChartTubeFrame_upper_mem_tangentAt P hω (nativeStageBrane stage) ψ Q₁
        hnd.2.1 hL₁' (hOpen (T.value_ball hb ⟨(s, 1), h₁⟩)) hq (show Eₛ from v)
      exact (congrArg (fun e : Eₛ ≃L[ℝ] Eₛ ↦ e v ∈ Q₁) (hAtFrame (s, 1) h₁)).to_iff.trans
        (h.trans (congrArg (fun z : Mₛ ↦ (nativeStageBrane stage).TangentAt z (show Eₛ from v))
          (hAt (s, 1) h₁).symm).to_iff)
  · intro o u hu
    apply ContinuousMap.ext
    rintro ⟨s, t⟩
    rw [T.map_zero_eq_tube, stationary_mixedStage_compactMap G u hu]
    have hx₀ : ψ.symm 0 = g.val chordStart := by
      rw [← h0]
      exact ψ.toPartialEquiv.left_inv hx
    change chordFlow P 0 (t : ℝ) (ψ.symm 0) = g.val t
    rw [hx₀]
    exact chord_eq_flow P (hω).isNondegenerate g t
  · obtain ⟨bound, hC, hnorm⟩ := exists_chordFlowChartTube_frameNormBounds
      P (hω).isNondegenerate ψ hball
    refine ⟨bound, hC, fun b hb w hw v ↦ ?_⟩
    let q := T.value b ⟨w, hw⟩
    have hq := T.value_ball hb ⟨w, hw⟩
    have hFr := T.frame_eq_tubeFrame hb hw
    have hnorm' := hnorm w.2 hw q (ball_subset_closedBall hq) (show Eₛ from v)
    change ‖T.frame b w v‖ ≤ bound * ‖(show Eₛ from v)‖ ∧
      ‖(show Eₛ from v)‖ ≤ bound * ‖T.frame b w v‖
    exact ((congrArg (fun e : Eₛ ≃L[ℝ] Eₛ ↦ ‖e v‖ ≤ bound * ‖(show Eₛ from v)‖ ∧
      ‖(show Eₛ from v)‖ ≤ bound * ‖e v‖) hFr).to_iff).2 hnorm'


end JainFirst.Pairwise
