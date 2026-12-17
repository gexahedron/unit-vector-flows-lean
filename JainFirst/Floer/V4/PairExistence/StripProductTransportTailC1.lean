module

public import JainFirst.Floer.V4.PairExistence.SphereStripTransportTailC1
public import JainFirst.Native.StripAnalysis.TailC1Product
public import JainFirst.Native.StripAnalysis.TailChartReadout
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.Strip

/-!
# Actual product rotation and raw position tail profiles

The finite rotation construction consumes the genuine normalized end chart
and gives simultaneous decay of each raw sphere coordinate and each rotation
matrix. These are the physical coefficients of the graph tube.
-/

public noncomputable section

open Filter Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "S" => Floer.closedStrip
local notation "Width" => Icc (0 : ℝ) 1
local notation "side" b => (ite (b = true) chordFinish chordStart)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)

variable {D : Type} [Fintype D]
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D

/-- Actual finite product frame profile in the native maximum norm. -/
theorem StripProductTransport.exists_certified_end_C1
    {u : C(Square, P)} (T : StripProductTransport u)
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate u d) (T.coords d).matrix)
    (positive : Bool) {a : P} (ha : ∀ t, u (side positive, t) = a)
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail positive) (𝓝 0))
    (hρ₀ : ∀ᶠ s in tail positive, 0 ≤ ρ s)
    (hRaw : ∀ d : D, ∃ C > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (fun z ↦ ofLp (stripMap u z d : Vec3)) S (s, t) ∧
      ‖ofLp (stripMap u (s, t) d : Vec3) - ofLp (a d : Vec3)‖ +
        ‖fderivWithin ℝ (fun z ↦ ofLp (stripMap u z d : Vec3)) S (s, t)‖ ≤ C * ρ s) :
    (∀ t, T.matrixMap (side positive, t) = T.matrixMap (side positive, stripTransportMidpoint)) ∧
    ∃ B > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
      ‖stripMap T.matrixMap (s, t) - T.matrixMap (side positive, stripTransportMidpoint)‖ +
        ‖fderivWithin ℝ (stripMap T.matrixMap) S (s, t)‖ ≤ B * ρ s := by
  have hEach (d : D) :
    ∃ B > (0 : ℝ), (∀ t, (T.coords d).matrix (side positive, t) =
      (T.coords d).matrix (side positive, stripTransportMidpoint)) ∧
      ∀ᶠ s in tail positive, ∀ t ∈ Width,
        ‖stripMap (T.coords d).matrix (s, t) - (T.coords d).matrix (side positive, stripTransportMidpoint)‖ +
          ‖fderivWithin ℝ (stripMap (T.coords d).matrix) S (s, t)‖ ≤ B * ρ s := by
    obtain ⟨C, hC, hr⟩ := hRaw d
    exact (hCert d).exists_end_C1 positive (fun t ↦ congrFun (ha t) d) hρ hC hr
  choose B hB hEnd hBound using hEach
  have hComp (d : D) : ∃ C > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (fun z ↦ stripMap T.matrixMap z d) S (s, t) ∧
      ‖stripMap T.matrixMap (s, t) d - T.matrixMap (side positive, stripTransportMidpoint) d‖ +
        ‖fderivWithin ℝ (fun z ↦ stripMap T.matrixMap z d) S (s, t)‖ ≤ C * ρ s := by
    refine ⟨B d, hB d, ?_⟩
    filter_upwards [hBound d] with s hs
    intro t ht
    exact ⟨((T.coords d).smooth.differentiableOn (by simp)) (s, t) ht, hs t ht⟩
  obtain ⟨C, hC, hProd⟩ := exists_closedStrip_tail_C1_pi (stripMap T.matrixMap)
    (T.matrixMap (side positive, stripTransportMidpoint)) hρ₀ hComp
  exact ⟨fun t ↦ funext fun d ↦ hEnd d t, C, hC, hProd.mono fun _ hs t ht ↦ (hs t ht).2⟩

/-- The centered chart profile gives the raw coordinates and the certified
rotation profile of that same actual product strip at the same end rate. -/
theorem StripProductTransport.exists_certified_end_C1_of_chart
    {u : C(Square, P)} (T : StripProductTransport u)
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate u d) (T.coords d).matrix)
    (hu : ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap u) S)
    (positive : Bool) {a : P} (ha : ∀ t, u (side positive, t) = a)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) P W ∞) (hs : a ∈ ψ.source) (hzero : ψ a = 0)
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail positive) (𝓝 0))
    (hρ₀ : ∀ᶠ s in tail positive, 0 ≤ ρ s) {C : ℝ} (hC : 0 < C)
    (hProfile : ∀ᶠ s in tail positive, ∀ t ∈ Width,
      stripMap u (s, t) ∈ ψ.source ∧
      ‖ψ (stripMap u (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ stripMap u) S (s, t)‖ ≤ C * ρ s) :
    (∀ t, T.matrixMap (side positive, t) = T.matrixMap (side positive, stripTransportMidpoint)) ∧
    ∃ B > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
      ‖(fun d ↦ ofLp (stripMap u (s, t) d : Vec3)) - (fun d ↦ ofLp (a d : Vec3))‖ +
      ‖fderivWithin ℝ (fun z d ↦ ofLp (stripMap u z d : Vec3)) S (s, t)‖ +
      ‖stripMap T.matrixMap (s, t) - T.matrixMap (side positive, stripTransportMidpoint)‖ +
      ‖fderivWithin ℝ (stripMap T.matrixMap) S (s, t)‖ ≤ B * ρ s := by
  have hRaw (d : D) := exists_closedStrip_tail_C1_smoothReadout ψ hs hzero
    (fun y ↦ ofLp (y d : Vec3))
    (contMDiff_unitSphere_raw.comp (contMDiff_apply (i := d))) hu hρ hC hProfile
  obtain ⟨hEnd, B, hB, hmat⟩ := T.exists_certified_end_C1 hCert positive ha hρ hρ₀ hRaw
  obtain ⟨A, hA, hraw⟩ := exists_closedStrip_tail_C1_pi (fun z d ↦ ofLp (stripMap u z d : Vec3))
    (fun d ↦ ofLp (a d : Vec3)) hρ₀ hRaw
  refine ⟨hEnd, A + B, add_pos hA hB, ?_⟩
  filter_upwards [hraw, hmat] with s hs hm
  intro t ht
  linarith [(hs t ht).2, hm t ht]

end JainFirst.Floer.V4
