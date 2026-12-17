module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialLimitingFrame
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialLimitingFrame
public import JainFirst.Floer.V4.PairExistence.RoundGraphRotationInverseDifferentiable
public import JainFirst.Native.StripAnalysis.StripProjectorTailC1
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.NormedSpace
import all JainFirst.Floer.Strip

/-! The true spatial graph boundary projections have the same first-jet decay
as the genuine compatible chord comparison. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open Floer JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option maxRecDepth 1800
set_option synthInstance.maxHeartbeats 125000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "v" => heightGraphStripStraightenedMap G X Y φ u
local notation "A₀" => roundGraphHeightPairData G φ X Y
local notation "J₀" => potentialProductStructure D
local notation "L" A => V2.decoratedLabels G A
local notation "edgeTime" b => (ite (b = true) chordFinish chordStart)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The actual limiting chord plane in the fixed comparison model. -/
@[expose] def roundGraphSpatialLimitPlaneIn (T : StripProductTransport v) (e : Fibre ≃L[ℝ] W)
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞) (q : Square)
    (hq : v q ∈ (ψ.source : Set P)) (c : StripTransverseModel Fibre) (b : Bool) : Submodule ℝ W :=
  (c.planes b 0).map ((roundGraphRotationChartEquiv G φ u T ψ q hq).symm.trans e).toLinearMap

/-- In any fixed Hilbert coordinate model the exact boundary projector converges
with its first derivative to the limiting projector of the actual chord plane. -/
theorem exists_roundGraphSpatial_projection_end_C1
    (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))
    (e : (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] W)
    (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
      𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2))
      (Dart E → UnitSphere) (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate v d) (T.coords d).matrix)
    (positive : Bool) {a : P} (ha : ∀ t, v (edgeTime positive, t) = a)
    (haψ : a ∈ (ψ.source : Set P)) (ha₀ : ψ a = 0) (c : StripTransverseModel Fibre)
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage (L X) c.lowerPlane)
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow A₀ 0 1 ⁻¹' L Y) c.upperPlane)
    (hc : (J₀).chartPushforward ψ.toOpenPartialHomeomorph 0 = c.principal 0)
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail positive) (𝓝 0))
    (hρ₀ : ∀ᶠ s in tail positive, 0 ≤ ρ s) {C : ℝ} (hC : 0 < C)
    (hProfile : ∀ᶠ s in tail positive, ∀ t ∈ Icc (0 : ℝ) 1,
      stripMap v (s, t) ∈ (ψ.source : Set P) ∧ ‖ψ (stripMap v (s, t))‖ +
        ‖fderivWithin ℝ (ψ ∘ stripMap v) closedStrip (s, t)‖ ≤ C * ρ s)
    (b : Bool) (hq₀ : v (edgeTime positive, stripTransportMidpoint) ∈ (ψ.source : Set P)) :
    StripProjectorTailC1 (fun s ↦ (roundGraphSpatialPlanes G φ u T b s).map e.toLinearMap)
      (roundGraphSpatialLimitPlaneIn G φ u T e ψ (edgeTime positive, stripTransportMidpoint) hq₀ c b)
      (tail positive) ρ := by
  let q₀ : Square := (edgeTime positive, stripTransportMidpoint)
  let e₀ := roundGraphRotationChartEquiv G φ u T ψ q₀ hq₀
  let H := fun z : Point ↦ (roundGraphRotationChartField G φ u T ψ z).inverse
  obtain ⟨-, B, hB, hTail⟩ :=
    exists_roundGraphSpatial_limitingFrame G φ u T ψ hCert positive ha haψ ha₀ c h₀ h₁ hc
      hρ hρ₀ hC hProfile
  have hRaw : ∀ᶠ s in tail positive, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ H closedStrip (s, t) ∧
      ‖H (s, t) - e₀.symm.toContinuousLinearMap‖ +
        ‖fderivWithin ℝ H closedStrip (s, t)‖ ≤ B * ρ s := by
    filter_upwards [hProfile, hTail] with s hs ht₀
    intro t ht
    refine ⟨differentiableWithinAt_roundGraphRotationChartField_inverse G φ u T ψ ht (hs t ht).1, ?_⟩
    let K := roundGraphRotationChartField G φ u T ψ
    let d := ‖K (s, t) - e₀.toContinuousLinearMap‖ + ‖fderivWithin ℝ K closedStrip (s, t)‖
    have hd : 0 ≤ d :=
      add_nonneg (ContinuousLinearMap.opNorm_nonneg (K (s, t) - e₀.toContinuousLinearMap))
        (ContinuousLinearMap.opNorm_nonneg (fderivWithin ℝ K closedStrip (s, t)))
    have h : d + ‖H (s, t) - e₀.symm.toContinuousLinearMap‖ +
        ‖fderivWithin ℝ H closedStrip (s, t)‖ ≤ B * ρ s := ht₀.2 t ht
    rw [add_assoc] at h
    exact (le_add_of_nonneg_left hd).trans h
  let t := roundGraphSpatialBoundaryHeight b
  have ht : t ∈ Icc (0 : ℝ) 1 := by cases b <;> norm_num [t, roundGraphSpatialBoundaryHeight]
  have hPlane : ∀ᶠ s in tail positive,
      roundGraphSpatialPlanes G φ u T b s = (c.planes b 0).map (H (s, t)).toLinearMap := by
    filter_upwards [hTail] with s hs
    have hc₀ : c.planes b s = c.planes b 0 := rfl
    rw [← hc₀]
    exact hs.1 b
  have hh := exists_transportedPlaneProjection_tail_C1 e H e₀.symm (c.planes b 0)
    (roundGraphSpatialPlanes G φ u T b) positive hρ hB hRaw t ht hPlane
  exact ⟨hh⟩

end JainFirst.Floer.V4

