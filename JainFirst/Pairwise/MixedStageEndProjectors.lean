module

public import JainFirst.Pairwise.MixedStageRotationChartTrace
public import JainFirst.Pairwise.MixedStageRotationTransitionBounds
public import JainFirst.Pairwise.MixedStageRotationFrameField
public import JainFirst.Native.StripAnalysis.StripProjectorTailC1
import all JainFirst.Floer.V4.PairExistence.StationaryCoordinateStructure
import all JainFirst.Floer.Strip
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! The two exact mixed-stage model planes at each compactified chord are
the C¹ limits of the true curved moving-boundary projectors. These estimates
hold in any fixed real Hilbert coordinates, without identifying two strips. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option maxRecDepth 1800
set_option synthInstance.maxHeartbeats 170000

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} {i o : mixedStageChord G (mixedStageRoundData axes) stage}
  (u : Strip (I := sphereProductModel (Dart E)) (mixedStageRoundData axes) i o)
  (T : StripProductTransport (chordFlowStraightenedMap
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Straight" => chordFlowStraightenedMap
  (SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)) u
local notation "A₀" => mixedStageRoundData axes
local notation "J₀" => potentialProductStructure D
local notation "edgeTime" b => (ite (b = true) chordFinish chordStart)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)

/-- The real coordinate of one boundary edge of the strip. -/
def mixedStageSpatialBoundaryHeight (b : Bool) : ℝ := if b then 1 else 0

variable (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
  𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2))
  (Dart E → UnitSphere) (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)

/-- The geometric end frame is the genuine rotation derivative followed by the
actual chart differential, also at compactified endpoints. -/
def mixedStageRotationChartEquiv (q : Square) (hq : Straight q ∈ ψ.source) : Fibre ≃L[ℝ] Fibre :=
  (T.tangentFromModel q).trans (partialChartFrame ψ (Straight q) hq)

theorem mixedStageRotationChartEquiv_toContinuousLinearMap (q : Square) (hq : Straight q ∈ ψ.source) :
    (mixedStageRotationChartEquiv G axes u T ψ q hq).toContinuousLinearMap =
      mixedStageRotationChartTransition G axes u ψ (mixedStageRotationChartParameter G axes u T q) := by
  apply ContinuousLinearMap.ext
  intro a
  exact (mixedStageRotationChartTransition_eq G axes u T ψ q hq a).symm

/-- At the exact chart centre this identifies the constant principal parts,
including on the chord at the compactified endpoint. -/
theorem mixedStageRotationChartEquiv_center_intertwines
    (q : Square) (hq : Straight q ∈ ψ.source) (hzero : ψ (Straight q) = 0)
    (c : StripTransverseModel Fibre)
    (hc : (J₀).chartPushforward ψ.toOpenPartialHomeomorph 0 = c.principal 0)
    (a : Fibre) :
    mixedStageRotationChartEquiv G axes u T ψ q hq (StripProductTransport.modelStructure (u := Straight) a) =
      c.principal 0 (mixedStageRotationChartEquiv G axes u T ψ q hq a) := by
  rw [← hc, partialChartStructure_center J₀ ψ hq hzero]
  change partialChartFrame ψ (Straight q) hq
    (T.tangentFromModel q (StripProductTransport.modelStructure (u := Straight) a)) =
      partialChartFrame ψ (Straight q) hq ((J₀).toEndomorphism (Straight q)
        ((partialChartFrame ψ (Straight q) hq).symm
          (partialChartFrame ψ (Straight q) hq (T.tangentFromModel q a))))
  rw [ContinuousLinearEquiv.symm_apply_apply, T.tangentFromModel_intertwines]

/-- Smoothness on the actual source patch gives differentiability within the
whole closed strip at any of its points, including either boundary. -/
theorem differentiableWithinAt_mixedStageRotationChartField_inverse
    {z : Point} (hz : z ∈ closedStrip) (hs : stripMap Straight z ∈ (ψ.source : Set P)) :
    DifferentiableWithinAt ℝ
      (fun y : Point ↦ (mixedStageRotationChartField G axes u T ψ y).inverse) closedStrip z := by
  let U : Set Point := stripMap Straight ⁻¹' (ψ.source : Set P)
  have hPar : Continuous stripParameter :=
    (contDiff_stripParameter_val (n := ∞)).continuous.subtype_mk _
  have hQ : Continuous (fun z : Point ↦ (stripParameter z.1, chordParameter z.2)) :=
    (hPar.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)
  have hw : Continuous (stripMap Straight) :=
    (Straight).continuous.comp hQ
  have hU : IsOpen U := ψ.open_source.preimage hw
  have hSource : z ∈ U := hs
  have hSmooth := (mixedStageRotationChartField_smooth G axes u T ψ (U := U) (fun _ hz ↦ hz.1)).2
  exact ((hSmooth z ⟨hSource, hz⟩).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hSource)) self_mem_nhdsWithin)

variable [Fintype V] [DecidableEq E]

/-- The true boundary planes on the end are the inverse chart images of the
actual constant chord planes. The same inverse field converges in the full
within-closed-strip first jet to the genuine centered chord frame. -/
theorem exists_mixedStageSpatial_limitingFrame
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate Straight d) (T.coords d).matrix)
    (positive : Bool) {a : P} (ha : ∀ t, Straight (edgeTime positive, t) = a)
    (haψ : a ∈ ψ.source) (ha₀ : ψ a = 0) (c : StripTransverseModel Fibre)
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage G.vertexConstraint c.lowerPlane)
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow A₀ 0 1 ⁻¹' edgeStage stage) c.upperPlane)
    (hc : (J₀).chartPushforward ψ.toOpenPartialHomeomorph 0 = c.principal 0)
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail positive) (𝓝 0))
    (hρ₀ : ∀ᶠ s in tail positive, 0 ≤ ρ s) {C : ℝ} (hC : 0 < C)
    (hProfile : ∀ᶠ s in tail positive, ∀ t ∈ Icc (0 : ℝ) 1,
      stripMap Straight (s, t) ∈ ψ.source ∧ ‖ψ (stripMap Straight (s, t))‖ +
        ‖fderivWithin ℝ (ψ ∘ stripMap Straight) closedStrip (s, t)‖ ≤ C * ρ s) :
    let q₀ : Square := (edgeTime positive, stripTransportMidpoint)
    let e₀ := mixedStageRotationChartEquiv G axes u T ψ q₀
      ((ha stripTransportMidpoint).symm ▸ haψ)
    let K := mixedStageRotationChartField G axes u T ψ
    let H := fun z : Point ↦ (K z).inverse
    (∀ w, e₀ (StripProductTransport.modelStructure (u := Straight) w) = c.principal 0 (e₀ w)) ∧
    ∃ B > 0, ∀ᶠ s in tail positive,
      (∀ b, mixedStageSpatialPlanes G φ axes u T b s =
        (c.planes b s).map (H (s, mixedStageSpatialBoundaryHeight b)).toLinearMap) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖K (s, t) - e₀.toContinuousLinearMap‖ +
        ‖fderivWithin ℝ K closedStrip (s, t)‖ + ‖H (s, t) - e₀.symm.toContinuousLinearMap‖ +
        ‖fderivWithin ℝ H closedStrip (s, t)‖ ≤ B * ρ s) := by
  let q₀ : Square := (edgeTime positive, stripTransportMidpoint)
  have hq₀ : Straight q₀ ∈ ψ.source := (ha stripTransportMidpoint).symm ▸ haψ
  let e₀ := mixedStageRotationChartEquiv G axes u T ψ q₀ hq₀
  let K := mixedStageRotationChartField G axes u T ψ
  let H := fun z : Point ↦ (K z).inverse
  refine ⟨fun w ↦ mixedStageRotationChartEquiv_center_intertwines G axes u T ψ q₀
    hq₀ ((ha stripTransportMidpoint).symm ▸ ha₀) c hc w, ?_⟩
  obtain ⟨B, hB, hTail⟩ := exists_mixedStageRotationChartTransition_end_C1 G axes u T hCert
    positive ha ψ haψ ψ haψ ha₀ hρ hρ₀ hC hProfile
  refine ⟨B, hB, ?_⟩
  filter_upwards [hProfile, hTail] with s hSource hEst
  constructor
  · intro b
    have ht : (mixedStageSpatialBoundaryHeight b) ∈ Icc (0 : ℝ) 1 := by cases b <;> norm_num [mixedStageSpatialBoundaryHeight]
    have hParam : chordParameter (mixedStageSpatialBoundaryHeight b) = edgeTime b := by
      cases b <;> apply projIcc_of_mem
    have hz : stripMap Straight (s, mixedStageSpatialBoundaryHeight b) ∈ ψ.source := (hSource _ ht).1
    have hψ : Straight (stripParameter s, edgeTime b) ∈ ψ.source := by
      rw [← hParam]
      exact hz
    have hPlane : (mixedStageSpatialPlanes G φ axes u T b s).map (K (s, mixedStageSpatialBoundaryHeight b)).toLinearMap =
        c.planes b s := by
      change (mixedStageSpatialPlanes G φ axes u T b s).map
        (mixedStageRotationChartTransition G axes u ψ
          (mixedStageRotationChartParameter G axes u T
            (stripParameter s, chordParameter (mixedStageSpatialBoundaryHeight b)))).toLinearMap = c.planes b s
      rw [hParam]
      exact mixedStageRotationChartTransition_maps_planes G φ axes u T ψ h₀ h₁ b s hψ
    rw [← hPlane, ← Submodule.map_comp, ← ContinuousLinearMap.toLinearMap_comp]
    have hId : H (s, mixedStageSpatialBoundaryHeight b) ∘L K (s, mixedStageSpatialBoundaryHeight b) = ContinuousLinearMap.id ℝ Fibre :=
      ContinuousLinearMap.ext (mixedStageRotationChartField_inverse G axes u T ψ hz).1
    rw [hId]
    exact (Submodule.map_id _).symm
  · intro t ht
    have hLim := mixedStageRotationChartEquiv_toContinuousLinearMap G axes u T ψ q₀ hq₀
    change ‖K (s, t) - e₀.toContinuousLinearMap‖ + ‖fderivWithin ℝ K closedStrip (s, t)‖ +
      ‖H (s, t) - e₀.symm.toContinuousLinearMap‖ + ‖fderivWithin ℝ H closedStrip (s, t)‖ ≤ _
    have hLim' : e₀.toContinuousLinearMap = _ := hLim
    rw [← ContinuousLinearMap.inverse_equiv, hLim']
    exact hEst t ht

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

omit [Fintype V] [DecidableEq E] in
/-- The actual limiting chord plane in the fixed comparison model. -/
@[expose] def mixedStageSpatialLimitPlaneIn (e : Fibre ≃L[ℝ] W) (q : Square)
    (hq : Straight q ∈ (ψ.source : Set P)) (c : StripTransverseModel Fibre) (b : Bool) : Submodule ℝ W :=
  (c.planes b 0).map ((mixedStageRotationChartEquiv G axes u T ψ q hq).symm.trans e).toLinearMap

/-- In any fixed Hilbert coordinate model the exact boundary projector converges
with its first derivative to the limiting projector of the actual chord plane. -/
theorem exists_mixedStageSpatial_projection_end_C1
    (e : (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] W)
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate Straight d) (T.coords d).matrix)
    (positive : Bool) {a : P} (ha : ∀ t, Straight (edgeTime positive, t) = a)
    (haψ : a ∈ (ψ.source : Set P)) (ha₀ : ψ a = 0) (c : StripTransverseModel Fibre)
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage G.vertexConstraint c.lowerPlane)
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow A₀ 0 1 ⁻¹' edgeStage stage) c.upperPlane)
    (hc : (J₀).chartPushforward ψ.toOpenPartialHomeomorph 0 = c.principal 0)
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail positive) (𝓝 0))
    (hρ₀ : ∀ᶠ s in tail positive, 0 ≤ ρ s) {C : ℝ} (hC : 0 < C)
    (hProfile : ∀ᶠ s in tail positive, ∀ t ∈ Icc (0 : ℝ) 1,
      stripMap Straight (s, t) ∈ (ψ.source : Set P) ∧ ‖ψ (stripMap Straight (s, t))‖ +
        ‖fderivWithin ℝ (ψ ∘ stripMap Straight) closedStrip (s, t)‖ ≤ C * ρ s)
    (b : Bool) (hq₀ : Straight (edgeTime positive, stripTransportMidpoint) ∈ (ψ.source : Set P)) :
    StripProjectorTailC1 (fun s ↦ (mixedStageSpatialPlanes G φ axes u T b s).map e.toLinearMap)
      (mixedStageSpatialLimitPlaneIn G axes u T ψ e (edgeTime positive, stripTransportMidpoint) hq₀ c b)
      (tail positive) ρ := by
  let q₀ : Square := (edgeTime positive, stripTransportMidpoint)
  let e₀ := mixedStageRotationChartEquiv G axes u T ψ q₀ hq₀
  let H := fun z : Point ↦ (mixedStageRotationChartField G axes u T ψ z).inverse
  obtain ⟨-, B, hB, hTail⟩ :=
    exists_mixedStageSpatial_limitingFrame G φ axes u T ψ hCert positive ha haψ ha₀ c h₀ h₁ hc
      hρ hρ₀ hC hProfile
  have hRaw : ∀ᶠ s in tail positive, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ H closedStrip (s, t) ∧
      ‖H (s, t) - e₀.symm.toContinuousLinearMap‖ +
        ‖fderivWithin ℝ H closedStrip (s, t)‖ ≤ B * ρ s := by
    filter_upwards [hProfile, hTail] with s hs ht₀
    intro t ht
    refine ⟨differentiableWithinAt_mixedStageRotationChartField_inverse G axes u T ψ ht (hs t ht).1, ?_⟩
    let K := mixedStageRotationChartField G axes u T ψ
    let d := ‖K (s, t) - e₀.toContinuousLinearMap‖ + ‖fderivWithin ℝ K closedStrip (s, t)‖
    have hd : 0 ≤ d :=
      add_nonneg (ContinuousLinearMap.opNorm_nonneg (K (s, t) - e₀.toContinuousLinearMap))
        (ContinuousLinearMap.opNorm_nonneg (fderivWithin ℝ K closedStrip (s, t)))
    have h : d + ‖H (s, t) - e₀.symm.toContinuousLinearMap‖ +
        ‖fderivWithin ℝ H closedStrip (s, t)‖ ≤ B * ρ s := ht₀.2 t ht
    rw [add_assoc] at h
    exact (le_add_of_nonneg_left hd).trans h
  let t := mixedStageSpatialBoundaryHeight b
  have ht : t ∈ Icc (0 : ℝ) 1 := by cases b <;> norm_num [t, mixedStageSpatialBoundaryHeight]
  have hPlane : ∀ᶠ s in tail positive,
      mixedStageSpatialPlanes G φ axes u T b s = (c.planes b 0).map (H (s, t)).toLinearMap := by
    filter_upwards [hTail] with s hs
    have hc₀ : c.planes b s = c.planes b 0 := rfl
    rw [← hc₀]
    exact hs.1 b
  have hh := exists_transportedPlaneProjection_tail_C1 e H e₀.symm (c.planes b 0)
    (mixedStageSpatialPlanes G φ axes u T b) positive hρ hB hRaw t ht hPlane
  exact ⟨hh⟩

end JainFirst.Pairwise
