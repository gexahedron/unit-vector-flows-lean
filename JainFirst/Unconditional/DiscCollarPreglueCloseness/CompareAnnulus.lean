module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.PreglueCore
import all JainFirst.StripBubble3Boundary

/-! Uniform proximity on the original straightened annulus pulls back to
the literal time-dependent full chord on the original physical strip. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 NativeDiscFacePreglue StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem boundaryAffine_sideCoordinate_readback (upper : Bool) (s : ℝ) (p : ℝ × ℝ) :
    boundaryAffine upper s 1 (sideCoordinate upper s p) = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
  apply Complex.ext
  · cases upper <;> simp [boundaryAffine,sideCoordinate]
  · cases upper <;> simp [boundaryAffine,sideCoordinate]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {D : StripData form} {L₀ L₁ : Set M} {x : HamiltonianChord D L₀ L₁}

theorem nativePhysicalAnnulusCloseToChord
    (hω : form.IsSymplectic) (u : ℕ → Strip D x x) (upper : Bool) (s : ℝ)
    (ε : ℕ → ℝ)
    (hRadial : ∀ η > (0 : ℝ), ∃ b > (0 : ℝ), b ≤ 1 / 2 ∧ ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ 2 * ε n * R ≤ ‖z‖ ∧ ‖z‖ ≤ b},
        dist ((chordFlowStraightenedStrip hω (u n)).complexMap
          (boundaryAffine upper s 1 z)) (x.val chordStart) < η) :
    ∀ η > (0 : ℝ), ∃ b > (0 : ℝ), b ≤ 1 / 2 ∧ ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ p ∈ closedStrip, 2 * ε n * R ≤ ‖sideCoordinate upper s p‖ →
        ‖sideCoordinate upper s p‖ ≤ b →
        dist (stripMap (u n).map p) (x.val (chordParameter p.2)) < η := by
  intro η hη
  obtain ⟨δ,hδ,hFlow⟩ := actualBoundaryFlow_uniform (D := D) hω false η hη
  obtain ⟨b,hb,hbhalf,R,hR,hN⟩ := hRadial δ hδ
  refine ⟨b,hb,hbhalf,R,hR,?_⟩
  filter_upwards [hN] with n hn p hp hpR hpb
  let z := sideCoordinate upper s p
  let q := boundaryAffine upper s 1 z
  have hq : q = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I :=
    boundaryAffine_sideCoordinate_readback upper s p
  have hqi : q.im = p.2 := by rw [hq]; simp
  have hqr : q.re = p.1 := by rw [hq]; simp
  have hqs : q ∈ complexStrip := by
    change q.im ∈ Icc (0 : ℝ) 1
    rwa [hqi]
  have hsmall := hn z ⟨sideCoordinate_mem_halfPlane upper s hp,hpR,hpb⟩
  change dist ((chordFlowStraightenedStrip hω (u n)).complexMap q) (x.val chordStart) < δ at hsmall
  have H := hFlow p.2 p.2 hp hp _ _ (by rwa [sub_self,abs_zero]) hsmall
  have hRecover := chordFlowStraightenedStrip_complexMap_recover hω (u n) hqs
  rw [hqi] at hRecover
  have hOriginal : (u n).complexMap q = stripMap (u n).map p := by
    change stripMap (u n).map (q.re,q.im) = _
    rw [hqr,hqi]
  change dist (chordFlow D 0 p.2 ((chordFlowStraightenedStrip hω (u n)).complexMap q))
    (chordFlow D 0 p.2 (x.val chordStart)) < η at H
  rw [hRecover,hOriginal] at H
  simpa only [projIcc_of_mem zero_le_one hp, chord_eq_flow D hω.isNondegenerate x
    (⟨p.2,hp⟩ : ChordInterval)] using H

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.boundaryAffine_sideCoordinate_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.boundaryAffine_sideCoordinate_readback

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.nativePhysicalAnnulusCloseToChord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.nativePhysicalAnnulusCloseToChord
