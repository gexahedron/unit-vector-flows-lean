module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRotationChartTrace
public import JainFirst.Floer.V4.PairExistence.RoundGraphRotationTransitionBounds
public import JainFirst.Floer.V4.PairExistence.RoundGraphRotationFrameField
public import JainFirst.Floer.V4.PairExistence.StripProductTransportStructure
public import JainFirst.Native.StripAnalysis.TransverseModel
import all JainFirst.Floer.Strip

/-!
# Limiting boundary pairs of the actual spatial graph strip

The certified rotation transition converges to one actual centered chart differential.
That limit transports the two curved trace constraints to the chord's transverse pair
and intertwines the exact constant principal endomorphisms.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open Floer JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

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

/-- The real coordinate of one boundary edge of the strip. -/
def roundGraphSpatialBoundaryHeight (b : Bool) : ℝ := if b then 1 else 0

variable (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
  𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2))
  (Dart E → UnitSphere) (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)

/-- The geometric end frame is the genuine rotation derivative followed by the
actual chart differential, also at compactified endpoints. -/
def roundGraphRotationChartEquiv (q : Square) (hq : v q ∈ ψ.source) : Fibre ≃L[ℝ] Fibre :=
  (T.tangentFromModel q).trans (partialChartFrame ψ (v q) hq)

theorem roundGraphRotationChartEquiv_toContinuousLinearMap (q : Square) (hq : v q ∈ ψ.source) :
    (roundGraphRotationChartEquiv G φ u T ψ q hq).toContinuousLinearMap =
      roundGraphRotationChartTransition G φ u ψ (roundGraphRotationChartParameter G φ u T q) := by
  apply ContinuousLinearMap.ext
  intro a
  exact (roundGraphRotationChartTransition_eq G φ u T ψ q hq a).symm

/-- At the exact chart centre this identifies the constant principal parts,
including on the chord at the compactified endpoint. -/
theorem roundGraphRotationChartEquiv_center_intertwines
    (q : Square) (hq : v q ∈ ψ.source) (hzero : ψ (v q) = 0)
    (c : StripTransverseModel Fibre)
    (hc : (J₀).chartPushforward ψ.toOpenPartialHomeomorph 0 = c.principal 0)
    (a : Fibre) :
    roundGraphRotationChartEquiv G φ u T ψ q hq (StripProductTransport.modelStructure (u := v) a) =
      c.principal 0 (roundGraphRotationChartEquiv G φ u T ψ q hq a) := by
  rw [← hc, partialChartStructure_center J₀ ψ hq hzero]
  change partialChartFrame ψ (v q) hq
    (T.tangentFromModel q (StripProductTransport.modelStructure (u := v) a)) =
      partialChartFrame ψ (v q) hq ((J₀).toEndomorphism (v q)
        ((partialChartFrame ψ (v q) hq).symm
          (partialChartFrame ψ (v q) hq (T.tangentFromModel q a))))
  rw [ContinuousLinearEquiv.symm_apply_apply, T.tangentFromModel_intertwines]

/-- The true boundary planes on the end are the inverse chart images of the
actual constant chord planes. The same inverse field converges in the full
within-closed-strip first jet to the genuine centered chord frame. -/
theorem exists_roundGraphSpatial_limitingFrame
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate v d) (T.coords d).matrix)
    (positive : Bool) {a : P} (ha : ∀ t, v (edgeTime positive, t) = a)
    (haψ : a ∈ ψ.source) (ha₀ : ψ a = 0) (c : StripTransverseModel Fibre)
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage (L X) c.lowerPlane)
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow A₀ 0 1 ⁻¹' L Y) c.upperPlane)
    (hc : (J₀).chartPushforward ψ.toOpenPartialHomeomorph 0 = c.principal 0)
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail positive) (𝓝 0))
    (hρ₀ : ∀ᶠ s in tail positive, 0 ≤ ρ s) {C : ℝ} (hC : 0 < C)
    (hProfile : ∀ᶠ s in tail positive, ∀ t ∈ Icc (0 : ℝ) 1,
      stripMap v (s, t) ∈ ψ.source ∧ ‖ψ (stripMap v (s, t))‖ +
        ‖fderivWithin ℝ (ψ ∘ stripMap v) closedStrip (s, t)‖ ≤ C * ρ s) :
    let q₀ : Square := (edgeTime positive, stripTransportMidpoint)
    let e₀ := roundGraphRotationChartEquiv G φ u T ψ q₀
      ((ha stripTransportMidpoint).symm ▸ haψ)
    let K := roundGraphRotationChartField G φ u T ψ
    let H := fun z : Point ↦ (K z).inverse
    (∀ w, e₀ (StripProductTransport.modelStructure (u := v) w) = c.principal 0 (e₀ w)) ∧
    ∃ B > 0, ∀ᶠ s in tail positive,
      (∀ b, roundGraphSpatialPlanes G φ u T b s =
        (c.planes b s).map (H (s, roundGraphSpatialBoundaryHeight b)).toLinearMap) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖K (s, t) - e₀.toContinuousLinearMap‖ +
        ‖fderivWithin ℝ K closedStrip (s, t)‖ + ‖H (s, t) - e₀.symm.toContinuousLinearMap‖ +
        ‖fderivWithin ℝ H closedStrip (s, t)‖ ≤ B * ρ s) := by
  let q₀ : Square := (edgeTime positive, stripTransportMidpoint)
  have hq₀ : v q₀ ∈ ψ.source := (ha stripTransportMidpoint).symm ▸ haψ
  let e₀ := roundGraphRotationChartEquiv G φ u T ψ q₀ hq₀
  let K := roundGraphRotationChartField G φ u T ψ
  let H := fun z : Point ↦ (K z).inverse
  refine ⟨fun w ↦ roundGraphRotationChartEquiv_center_intertwines G φ u T ψ q₀
    hq₀ ((ha stripTransportMidpoint).symm ▸ ha₀) c hc w, ?_⟩
  obtain ⟨B, hB, hTail⟩ := exists_roundGraphRotationChartTransition_end_C1 G φ u T hCert
    positive ha ψ haψ ψ haψ ha₀ hρ hρ₀ hC hProfile
  refine ⟨B, hB, ?_⟩
  filter_upwards [hProfile, hTail] with s hSource hEst
  constructor
  · intro b
    have ht : (roundGraphSpatialBoundaryHeight b) ∈ Icc (0 : ℝ) 1 := by cases b <;> norm_num [roundGraphSpatialBoundaryHeight]
    have hParam : chordParameter (roundGraphSpatialBoundaryHeight b) = edgeTime b := by
      cases b <;> apply projIcc_of_mem
    have hz : stripMap v (s, roundGraphSpatialBoundaryHeight b) ∈ ψ.source := (hSource _ ht).1
    have hψ : v (stripParameter s, edgeTime b) ∈ ψ.source := by
      rw [← hParam]
      exact hz
    have hPlane : (roundGraphSpatialPlanes G φ u T b s).map (K (s, roundGraphSpatialBoundaryHeight b)).toLinearMap =
        c.planes b s := by
      change (roundGraphSpatialPlanes G φ u T b s).map
        (roundGraphRotationChartTransition G φ u ψ
          (roundGraphRotationChartParameter G φ u T
            (stripParameter s, chordParameter (roundGraphSpatialBoundaryHeight b)))).toLinearMap = c.planes b s
      rw [hParam]
      exact roundGraphRotationChartTransition_maps_planes G φ u T ψ h₀ h₁ b s hψ
    rw [← hPlane, ← Submodule.map_comp, ← ContinuousLinearMap.toLinearMap_comp]
    have hId : H (s, roundGraphSpatialBoundaryHeight b) ∘L K (s, roundGraphSpatialBoundaryHeight b) = ContinuousLinearMap.id ℝ Fibre :=
      ContinuousLinearMap.ext (roundGraphRotationChartField_inverse G φ u T ψ hz).1
    rw [hId]
    exact (Submodule.map_id _).symm
  · intro t ht
    have hLim := roundGraphRotationChartEquiv_toContinuousLinearMap G φ u T ψ q₀ hq₀
    change ‖K (s, t) - e₀.toContinuousLinearMap‖ + ‖fderivWithin ℝ K closedStrip (s, t)‖ +
      ‖H (s, t) - e₀.symm.toContinuousLinearMap‖ + ‖fderivWithin ℝ H closedStrip (s, t)‖ ≤ _
    have hLim' : e₀.toContinuousLinearMap = _ := hLim
    rw [← ContinuousLinearMap.inverse_equiv, hLim']
    exact hEst t ht

end JainFirst.Floer.V4

