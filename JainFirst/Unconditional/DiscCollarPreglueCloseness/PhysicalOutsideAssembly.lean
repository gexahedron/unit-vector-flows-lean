module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.CompareExterior

/-! The retained source is uniformly near its full stationary chord off
the true shrinking insertion core. The macroscopic body and moving neck
use the same chart, mark, translations and scale. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 NativeDiscFacePreglue StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {D : StripData form} {L₀ L₁ : Set M} {x : HamiltonianChord D L₀ L₁}

theorem nativePhysicalOutside_of_originalAnnulus_and_exterior
    (hω : form.IsSymplectic) (u : ℕ → Strip D x x) (upper : Bool) (s L : ℝ)
    (ε : ℕ → ℝ)
    (hBody : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap)
      (chordStationaryStrip D x).complexMap atTop (complexStrip \ {boundaryAffine upper s 1 0}))
    (hLeft : ∀ η > 0, ∀ᶠ n in atTop, ∀ σ ≤ stripParameter (-L), ∀ τ : ChordInterval,
      dist ((u n).map (σ,τ)) (x.val τ) < η)
    (hRight : ∀ η > 0, ∀ᶠ n in atTop, ∀ σ ≥ stripParameter L, ∀ τ : ChordInterval,
      dist ((u n).map (σ,τ)) (x.val τ) < η)
    (hRadial : ∀ η > (0 : ℝ), ∃ b > (0 : ℝ), b ≤ 1 / 2 ∧ ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ 2 * ε n * R ≤ ‖z‖ ∧ ‖z‖ ≤ b},
        dist ((chordFlowStraightenedStrip hω (u n)).complexMap
          (boundaryAffine upper s 1 z)) (x.val chordStart) < η) :
    ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ p ∈ closedStrip,
      ε n * R ≤ ‖sideCoordinate upper s p‖ →
        dist (stripMap (u n).map p) (x.val (chordParameter p.2)) < η := by
  intro η hη
  obtain ⟨b,hb,_hbHalf,R,hR,hA⟩ :=
    nativePhysicalAnnulusCloseToChord hω u upper s ε hRadial η hη
  have hE := nativePhysicalExteriorCloseToChord u upper s L hBody hLeft hRight b hb η hη
  refine ⟨2 * R, by positivity, ?_⟩
  filter_upwards [hA,hE] with n hnA hnE p hp hR'
  by_cases h : ‖sideCoordinate upper s p‖ ≤ b
  · exact hnA p hp (by simpa only [← mul_assoc, mul_comm (ε n) 2] using hR') h
  · exact hnE p hp (lt_of_not_ge h).le

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.nativePhysicalOutside_of_originalAnnulus_and_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.nativePhysicalOutside_of_originalAnnulus_and_exterior
