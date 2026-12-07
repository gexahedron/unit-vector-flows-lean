module

public import JainFirst.Pairwise.NativeContinuationEndpointAreaApplication
public import JainFirst.Pairwise.NativeContinuationEndpointCapsFamilyApplication

/-!
# Arbitrarily small full-product endpoint caps for all exact-tail families

The allowance is chosen before the family, its neck parameters, and its
solutions. Each solution has its own sufficiently late pair of cuts. The
literal general-clock pullback and the full original endpoint paths remain
those of the geometric cap theorem.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace NativeCylindricalEdgeFirst

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {D : Type} [Fintype D] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR) (forward : Bool)

local notation "M" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "σ" => edgeForm D
local notation "endClock" => movingBoundaryClock forward chordStart

section BothEnds

variable {K : ContinuationData (edgeForm D)}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {u : ContinuationStrip K lower upper input output}
  {L : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))}
  {U : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {n : ℕ} {ψminus ψplus : PartialDiffeomorph
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) 𝓘(ℝ, BoundaryCoordinates n)
    (CobordismFixedBoundaryAmbient (D → UnitSphere)) (BoundaryCoordinates n) ∞}
  {clock : ℝ → ℝ} {cutMinus cutPlus : ℝ}

/-- Signed area of the exact negative cap for the same-endpoint clock. -/
def SameEndFullProductEndpointCaps.negativeArea
    (caps : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      clock cutMinus cutPlus) (k : ℕ) : ℝ :=
  ∫ z in unitSquare, planeAreaDensity (σ).val
    (endpointShearedCap W endClock
      (stripChartCap ψminus (stripMap u.map) (caps.negativeCut k))) z

/-- Signed area of the exact positive cap for that same clock. -/
def SameEndFullProductEndpointCaps.positiveArea
    (caps : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      clock cutMinus cutPlus) (k : ℕ) : ℝ :=
  ∫ z in unitSquare, planeAreaDensity (σ).val
    (endpointShearedCap W endClock
      (stripChartCap ψplus (stripMap u.map) (caps.positiveCut k))) z

/-- Both transported cap areas vanish, for arbitrary neck-dependent tail
thresholds and the same retained pair of cut sequences. -/
theorem SameEndFullProductEndpointCaps.sheared_area_tendsto
    (caps : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      clock cutMinus cutPlus)
    (hMinus : ∀ t, output t = output chordStart)
    (hPlus : ∀ t, input t = input chordStart) :
    Tendsto (fun k ↦ |caps.negativeArea W forward k| + |caps.positiveArea W forward k|)
      atTop (𝓝 0) := by
  have hclock : |endClock| ≤ 1 := by
    rw [abs_of_nonneg (movingBoundaryClock_mem_Icc forward chordStart).1]
    exact (movingBoundaryClock_mem_Icc forward chordStart).2
  have hm := tendsto_area_endpointShearedCap_atOutput W u.map
    (fun t ↦ (u.atOutput t).trans (hMinus t)) caps.negative_tendsto
    caps.negative_raw caps.negative_raw_area hclock
  have hp := tendsto_area_endpointShearedCap_atInput W u.map
    (fun t ↦ (u.atInput t).trans (hPlus t)) caps.positive_tendsto
    caps.positive_raw caps.positive_raw_area hclock
  simpa only [negativeArea, positiveArea, abs_zero, zero_add] using hm.abs.add hp.abs

/-- A solution-dependent later index attains any prescribed allowance,
uniform in every family and neck parameter. -/
theorem SameEndFullProductEndpointCaps.exists_small_area_cuts
    (caps : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      clock cutMinus cutPlus)
    (hMinus : ∀ t, output t = output chordStart)
    (hPlus : ∀ t, input t = input chordStart) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N,
      |caps.negativeArea W forward k| + |caps.positiveArea W forward k| < ε := by
  have h := (caps.sheared_area_tendsto W forward hMinus hPlus).eventually
    (Iio_mem_nhds hε)
  exact eventually_atTop.1 h

end BothEnds

/-- The complete same-endpoint chart family with its area allowance. The
charts and allowance precede all family data, clocks, thresholds and solutions. -/
def SmallSameEndFullProductCapCharts (A : StripData σ)
    (L : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (U : Set M)
    (input output : C(ChordInterval, M)) : Prop :=
  ∃ (n : ℕ) (ψminus ψplus : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n)
    M (BoundaryCoordinates n) ∞),
    ∀ ε > (0 : ℝ), ∀ (P : Type) (data : P → ContinuationData σ)
      (lower upper : P → ChordInterval → Set M)
      (clock : P → ℝ → ℝ) (cutMinus cutPlus : P → ℝ),
      (∀ p, ∀ᶠ r in atBot, (data p).AgreesOnSlice A r) →
      (∀ p, ∀ᶠ r in atTop, (data p).AgreesOnSlice A r) →
      (∀ p, ∀ᶠ r in atBot, lower p (stripParameter r) =
        cobordismFixedBoundaryLower (movingProfile W forward chordStart) L) →
      (∀ p, ∀ᶠ r in atTop, lower p (stripParameter r) =
        cobordismFixedBoundaryLower (movingProfile W forward chordStart) L) →
      (∀ p, lower p chordStart =
        cobordismFixedBoundaryLower (movingProfile W forward chordStart) L) →
      (∀ p, lower p chordFinish =
        cobordismFixedBoundaryLower (movingProfile W forward chordStart) L) →
      (∀ p c, upper p c = U) →
      (∀ p a, a ≤ cutMinus p → clock p a = endClock) →
      (∀ p a, cutPlus p ≤ a → clock p a = endClock) →
      ∀ (p : P) (u : ContinuationStrip (data p) (lower p) (upper p) input output),
        ∃ caps : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
          (clock p) (cutMinus p) (cutPlus p),
          ∃ N : ℕ, ∀ k ≥ N,
            |caps.negativeArea W forward k| + |caps.positiveArea W forward k| < ε

/-- The geometric cap family itself implies the area allowance once the
original endpoint chords are constant. No area-bound hypothesis is added. -/
theorem smallSameEndFullProductCapCharts_of_caps
    (A : StripData σ) (L : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    (U : Set M) (input output : C(ChordInterval, M))
    (hMinus : ∀ t, output t = output chordStart)
    (hPlus : ∀ t, input t = input chordStart)
    (hCharts : SameEndFullProductCapCharts W forward A L U input output) :
    SmallSameEndFullProductCapCharts W forward A L U input output := by
  obtain ⟨n, ψminus, ψplus, hCaps⟩ := hCharts
  refine ⟨n, ψminus, ψplus, ?_⟩
  intro ε hε P data lower upper clock cutMinus cutPlus hdataMinus hdataPlus
    hlowerMinus hlowerPlus hlowerMinusEnd hlowerPlusEnd hupper hclockMinus hclockPlus p u
  obtain ⟨caps⟩ := hCaps P data lower upper clock cutMinus cutPlus hdataMinus hdataPlus
    hlowerMinus hlowerPlus hlowerMinusEnd hlowerPlusEnd hupper hclockMinus hclockPlus p u
  exact ⟨caps, caps.exists_small_area_cuts W forward hMinus hPlus hε⟩

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
