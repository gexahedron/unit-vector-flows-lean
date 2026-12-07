module

public import JainFirst.Pairwise.NativeContinuationEndpointAreaProduct
public import JainFirst.Pairwise.NativeContinuationEndpointAreaVanishing
public import JainFirst.Pairwise.NativeContinuationEndpointCapsApplication
import all JainFirst.Floer.StripDomain
import all JainFirst.StripRelativeClassSmooth

/-!
# Vanishing areas of the actual full-product endpoint caps

The original compactification controls the primitive on the attaching edge.
The opposite radial edge is exactly the original constant endpoint. Therefore
the explicit shear correction tends to zero, while the actual original cap
area already tends to zero. The same chosen full-product caps consequently
have arbitrarily small area after a common later cut.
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
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "P" => 𝓘(ℝ, Point)

/-- The exact endpoint shear does not spoil vanishing area at the original
positive end. No rate, norm estimate or confinement premise is added. -/
theorem tendsto_area_endpointShearedCap_atInput
    (u : C(Square, M)) {x : M} (hend : ∀ t, u (chordFinish, t) = x)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {caps : ℕ → Point → M} {L₀ L₁ : Set M}
    (hcaps : ∀ k, RadialEndpointCapAt («I» := I) (caps k) x
      (fun t ↦ stripMap u (a k, t)) L₀ L₁)
    (harea : Tendsto (fun k ↦ ∫ z in unitSquare,
      planeAreaDensity (edgeForm D).val (caps k) z) atTop (𝓝 0))
    {e : ℝ} (he : |e| ≤ 1) :
    Tendsto (fun k ↦ ∫ z in unitSquare,
      planeAreaDensity (edgeForm D).val (endpointShearedCap W e (caps k)) z)
      atTop (𝓝 0) := by
  let F : M → ℝ := fun q ↦ PlanarGraphContinuation.primitive
    W.outgoingProfile W.incomingProfile q.1.1.re
  have hF : Continuous F :=
    (PlanarGraphContinuation.continuous_primitive
      (contDiff_cylindricalTestProfile W.H (W.C + 1)).continuous
      (contDiff_cylindricalTestProfile W.H (-W.C - 2)).continuous).comp
        (Complex.continuous_re.comp (continuous_fst.comp continuous_fst))
  have hsmall : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      |PlanarGraphContinuation.primitive W.outgoingProfile W.incomingProfile
          (endpointCapPlane (caps k) (1, t)).1 -
        PlanarGraphContinuation.primitive W.outgoingProfile W.incomingProfile
          (endpointCapPlane (caps k) (0, t)).1| ≤ ε := by
    intro ε hε
    filter_upwards [ha.eventually
      (eventually_scalar_readback_atInput u hend hF.continuousAt hε)] with k hk
    intro t _
    change |F (caps k (1, t)) - F (caps k (0, t))| ≤ ε
    rw [(hcaps k).attaching, (hcaps k).centre]
    exact (hk (Real.smoothTransition t)).le
  have hcorr := PlanarGraphContinuation.tendsto_endpointCapAreaCorrection_zero
    (e := fun _ : ℕ ↦ e) (f := fun k ↦ endpointCapPlane (caps k)) (fun _ ↦ he) hsmall
  have hadd := harea.add hcorr
  simp only [zero_add] at hadd
  apply hadd.congr'
  exact Eventually.of_forall fun k ↦
    (by simpa only [unitSquare] using
      (integral_planeAreaDensity_endpointShearedCap W e (hcaps k).smooth).symm)

/-- The same full-product statement holds at the original negative end. -/
theorem tendsto_area_endpointShearedCap_atOutput
    (u : C(Square, M)) {x : M} (hend : ∀ t, u (chordStart, t) = x)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atBot)
    {caps : ℕ → Point → M} {L₀ L₁ : Set M}
    (hcaps : ∀ k, RadialEndpointCapAt («I» := I) (caps k) x
      (fun t ↦ stripMap u (a k, t)) L₀ L₁)
    (harea : Tendsto (fun k ↦ ∫ z in unitSquare,
      planeAreaDensity (edgeForm D).val (caps k) z) atTop (𝓝 0))
    {e : ℝ} (he : |e| ≤ 1) :
    Tendsto (fun k ↦ ∫ z in unitSquare,
      planeAreaDensity (edgeForm D).val (endpointShearedCap W e (caps k)) z)
      atTop (𝓝 0) := by
  let F : M → ℝ := fun q ↦ PlanarGraphContinuation.primitive
    W.outgoingProfile W.incomingProfile q.1.1.re
  have hF : Continuous F :=
    (PlanarGraphContinuation.continuous_primitive
      (contDiff_cylindricalTestProfile W.H (W.C + 1)).continuous
      (contDiff_cylindricalTestProfile W.H (-W.C - 2)).continuous).comp
        (Complex.continuous_re.comp (continuous_fst.comp continuous_fst))
  have hsmall : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      |PlanarGraphContinuation.primitive W.outgoingProfile W.incomingProfile
          (endpointCapPlane (caps k) (1, t)).1 -
        PlanarGraphContinuation.primitive W.outgoingProfile W.incomingProfile
          (endpointCapPlane (caps k) (0, t)).1| ≤ ε := by
    intro ε hε
    filter_upwards [ha.eventually
      (eventually_scalar_readback_atOutput u hend hF.continuousAt hε)] with k hk
    intro t _
    change |F (caps k (1, t)) - F (caps k (0, t))| ≤ ε
    rw [(hcaps k).attaching, (hcaps k).centre]
    exact (hk (Real.smoothTransition t)).le
  have hcorr := PlanarGraphContinuation.tendsto_endpointCapAreaCorrection_zero
    (e := fun _ : ℕ ↦ e) (f := fun k ↦ endpointCapPlane (caps k)) (fun _ ↦ he) hsmall
  have hadd := harea.add hcorr
  simp only [zero_add] at hadd
  apply hadd.congr'
  exact Eventually.of_forall fun k ↦
    (by simpa only [unitSquare] using
      (integral_planeAreaDensity_endpointShearedCap W e (hcaps k).smooth).symm)

section BothEnds

variable {forward : Bool} {K : ContinuationData (edgeForm D)}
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

/-- The signed area of the actual negative pushed cap, retaining its original
chart, original strip, and chosen cut. -/
def FullProductEndpointCaps.negativeArea
    (caps : FullProductEndpointCaps W forward u L U ψminus ψplus) (k : ℕ) : ℝ :=
  ∫ z in unitSquare, planeAreaDensity (edgeForm D).val
    (endpointShearedCap W (movingBoundaryClock forward chordStart)
      (stripChartCap ψminus (stripMap u.map) (caps.negativeCut k))) z

/-- The signed area of the corresponding actual positive pushed cap. -/
def FullProductEndpointCaps.positiveArea
    (caps : FullProductEndpointCaps W forward u L U ψminus ψplus) (k : ℕ) : ℝ :=
  ∫ z in unitSquare, planeAreaDensity (edgeForm D).val
    (endpointShearedCap W (movingBoundaryClock forward chordFinish)
      (stripChartCap ψplus (stripMap u.map) (caps.positiveCut k))) z

/-- Both sheared cap areas vanish along the same two retained cut sequences.
Only constancy of the original zero-Hamiltonian chords is used. -/
theorem FullProductEndpointCaps.sheared_area_tendsto
    (caps : FullProductEndpointCaps W forward u L U ψminus ψplus)
    (hMinus : ∀ t, output t = output chordStart)
    (hPlus : ∀ t, input t = input chordStart) :
    Tendsto (fun k ↦ |caps.negativeArea W k| + |caps.positiveArea W k|)
      atTop (𝓝 0) := by
  have hclock (c : ChordInterval) : |movingBoundaryClock forward c| ≤ 1 := by
    rw [abs_of_nonneg (movingBoundaryClock_mem_Icc forward c).1]
    exact (movingBoundaryClock_mem_Icc forward c).2
  have hm := tendsto_area_endpointShearedCap_atOutput W u.map
    (fun t ↦ (u.atOutput t).trans (hMinus t)) caps.negative_tendsto
    caps.negative_raw caps.negative_raw_area (hclock chordStart)
  have hp := tendsto_area_endpointShearedCap_atInput W u.map
    (fun t ↦ (u.atInput t).trans (hPlus t)) caps.positive_tendsto
    caps.positive_raw caps.positive_raw_area (hclock chordFinish)
  simpa only [negativeArea, positiveArea, abs_zero, zero_add] using hm.abs.add hp.abs

/-- Any prescribed positive allowance works for the sum of absolute cap
areas, after a solution-dependent later index. No common cut location or
uniform decay rate over all solutions is asserted. -/
theorem FullProductEndpointCaps.exists_small_area_cuts
    (caps : FullProductEndpointCaps W forward u L U ψminus ψplus)
    (hMinus : ∀ t, output t = output chordStart)
    (hPlus : ∀ t, input t = input chordStart) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, |caps.negativeArea W k| + |caps.positiveArea W k| < ε := by
  have h := (caps.sheared_area_tendsto W hMinus hPlus).eventually (Iio_mem_nhds hε)
  exact eventually_atTop.1 h

end BothEnds

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
