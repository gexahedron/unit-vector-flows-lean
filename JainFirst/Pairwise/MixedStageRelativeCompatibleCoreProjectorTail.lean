module

public import JainFirst.Pairwise.MixedStageCompatibleCoreRotationChartTrace
public import JainFirst.Pairwise.MixedStageCompatibleCoreRotationTransitionBounds
public import JainFirst.Pairwise.MixedStageCompatibleCoreRotationFrameField
public import JainFirst.Native.StripAnalysis.StripProjectorTailC1
import all JainFirst.Floer.Strip
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Proper-stage relative projection profiles without a round core

The exponential frame profile and the exact boundary trace transport are
geometric. They apply to the original curved traces of a strip whose
interior complex structure need not be round. The limiting plane is
computed using the actual chord chart already used by the endpoint index
normalization.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6300000
set_option maxRecDepth 1800
set_option synthInstance.maxHeartbeats 170000

variable {V E : Type} [Fintype E] [Fintype V] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (u.straightened axes))

local notation "Dt" => Dart E
local notation "P" => (Dt → UnitSphere)
local notation "Iₛ" => sphereProductModel Dt
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "tail" b:max => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "Straight" => u.straightened axes

variable (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
  𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
  (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)

omit [Fintype V] [DecidableEq E] in
private theorem differentiableWithinAt_mixedStageRelativeCompatible_inverseField
    {z : Point} (hz : z ∈ closedStrip) (hs : stripMap Straight z ∈ ψ.source) :
    DifferentiableWithinAt ℝ (fun x : Point ↦ (mixedStageCompatibleCoreRotationChartField G axes u T ψ x).inverse)
      closedStrip z := by
  let S : Set Point := stripMap Straight ⁻¹' (ψ.source : Set P)
  have hPar : Continuous stripParameter := (contDiff_stripParameter_val (n := ∞)).continuous.subtype_mk _
  have hSource : Continuous (stripMap Straight) := (Straight).continuous.comp
    ((hPar.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd))
  have hS : IsOpen S := ψ.open_source.preimage hSource
  have hK := (mixedStageCompatibleCoreRotationChartField_smooth G axes u T ψ (U := S) (fun _ hx ↦ hx.1)).2
  exact ((hK z ⟨hs, hz⟩).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hS.mem_nhds hs)) self_mem_nhdsWithin)

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The measured projector of either true compatible-core moving boundary
trace has its value and first derivative controlled by the original
certified chord chart. No differential equation on the core is used here. -/
theorem exists_mixedStageRelativeCompatibleCore_projection_end_C1
    (e : Fibre ≃L[ℝ] W)
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate Straight d) (T.coords d).matrix)
    (positive : Bool) {a : P} (ha : ∀ t, Straight (side positive, t) = a)
    (haψ : a ∈ ψ.source) (ha₀ : ψ a = 0) (c : StripTransverseModel Fibre)
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage G.vertexConstraint c.lowerPlane)
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow (mixedStageRoundData axes) 0 1 ⁻¹' edgeStage stage) c.upperPlane)
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail positive) (𝓝 0))
    (hρ₀ : ∀ᶠ s in tail positive, 0 ≤ ρ s) {C : ℝ} (hC : 0 < C)
    (hProfile : ∀ᶠ s in tail positive, ∀ t ∈ Width, stripMap Straight (s, t) ∈ ψ.source ∧
      ‖ψ (stripMap Straight (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ stripMap Straight) closedStrip (s, t)‖ ≤ C * ρ s)
    (b : Bool) (hq₀ : Straight (side positive, stripTransportMidpoint) ∈ ψ.source) :
    let q₀ : Square := (side positive, stripTransportMidpoint)
    let e₀ := (T.tangentFromModel q₀).trans (partialChartFrame ψ (Straight q₀) hq₀)
    StripProjectorTailC1 (fun s ↦ (mixedStageCompatibleCoreSpatialPlanes G φ axes u T b s).map e.toLinearMap)
      ((c.planes b 0).map (e₀.symm.trans e).toLinearMap) (tail positive) ρ := by
  let q₀ : Square := (side positive, stripTransportMidpoint)
  let e₀ := (T.tangentFromModel q₀).trans (partialChartFrame ψ (Straight q₀) hq₀)
  let K := mixedStageCompatibleCoreRotationChartField G axes u T ψ
  let H := fun z : Point ↦ (K z).inverse
  let M₀ := mixedStageCompatibleCoreRotationChartTransition G axes u ψ
    (mixedStageCompatibleCoreRotationChartParameter G axes u T q₀)
  have hM : M₀ = e₀.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    exact mixedStageCompatibleCoreRotationChartTransition_eq G axes u T ψ q₀ hq₀ x
  obtain ⟨B,hB,hTail⟩ := exists_mixedStageCompatibleCoreRotationChartTransition_end_C1
    G axes u T hCert positive ha ψ haψ ψ haψ ha₀ hρ hρ₀ hC hProfile
  have hRaw : ∀ᶠ s in tail positive, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ H closedStrip (s, t) ∧
      ‖H (s, t) - e₀.symm.toContinuousLinearMap‖ +
        ‖fderivWithin ℝ H closedStrip (s, t)‖ ≤ B * ρ s := by
    filter_upwards [hProfile, hTail] with s hSrc hBound
    intro t ht
    refine ⟨differentiableWithinAt_mixedStageRelativeCompatible_inverseField G axes u T ψ ht (hSrc t ht).1, ?_⟩
    have hb := hBound t ht
    change ‖K (s, t) - M₀‖ + ‖fderivWithin ℝ K closedStrip (s, t)‖ +
      ‖H (s, t) - M₀.inverse‖ + ‖fderivWithin ℝ H closedStrip (s, t)‖ ≤ B * ρ s at hb
    rw [hM, ContinuousLinearMap.inverse_equiv, add_assoc] at hb
    have hn : 0 ≤ ‖K (s, t) - e₀.toContinuousLinearMap‖ + ‖fderivWithin ℝ K closedStrip (s, t)‖ :=
      add_nonneg (ContinuousLinearMap.opNorm_nonneg (K (s, t) - e₀.toContinuousLinearMap))
        (ContinuousLinearMap.opNorm_nonneg (fderivWithin ℝ K closedStrip (s, t)))
    exact (le_add_of_nonneg_left hn).trans hb
  let t : ℝ := ite (b = true) 1 0
  have ht : t ∈ Width := by cases b <;> norm_num [t]
  have hParam : chordParameter t = side b := by cases b <;> apply projIcc_of_mem
  have hPlane : ∀ᶠ s in tail positive,
      mixedStageCompatibleCoreSpatialPlanes G φ axes u T b s = (c.planes b 0).map (H (s, t)).toLinearMap := by
    filter_upwards [hProfile] with s hs
    have hz : stripMap Straight (s,t) ∈ ψ.source := (hs t ht).1
    have hz' : Straight (stripParameter s, side b) ∈ ψ.source := by rw [← hParam]; exact hz
    have hDirect : (mixedStageCompatibleCoreSpatialPlanes G φ axes u T b s).map (K (s,t)).toLinearMap =
        c.planes b 0 := by
      change (mixedStageCompatibleCoreSpatialPlanes G φ axes u T b s).map
        (mixedStageCompatibleCoreRotationChartTransition G axes u ψ
          (mixedStageCompatibleCoreRotationChartParameter G axes u T (stripParameter s, chordParameter t))).toLinearMap = _
      rw [hParam]
      exact mixedStageCompatibleCoreRotationChartTransition_maps_planes G φ axes u T ψ h₀ h₁ b s hz'
    rw [← hDirect, ← Submodule.map_comp, ← ContinuousLinearMap.toLinearMap_comp]
    have hId : H (s,t) ∘L K (s,t) = ContinuousLinearMap.id ℝ Fibre :=
      ContinuousLinearMap.ext (mixedStageCompatibleCoreRotationChartField_inverse G axes u T ψ hz).1
    rw [hId]
    exact (Submodule.map_id _).symm
  exact ⟨exists_transportedPlaneProjection_tail_C1 e H e₀.symm (c.planes b 0)
    (mixedStageCompatibleCoreSpatialPlanes G φ axes u T b) positive hρ hB hRaw t ht hPlane⟩

end JainFirst.Pairwise
