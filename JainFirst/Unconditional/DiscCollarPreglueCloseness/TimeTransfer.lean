module

public import JainFirst.ChordFlowConcentrationDensity
public import JainFirst.StripBubble3Boundary
import all JainFirst.StripBubble3Boundary

/-! Uniform control under the actual Hamiltonian time map, on the full
compact target. This changes neither the neck's original node nor its
mark and applies at both genuine signs of the physical edge. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {D : StripData form} {L₀ L₁ : Set M} {x : HamiltonianChord D L₀ L₁}

omit [I.Boundaryless] in
theorem actualBoundaryFlow_uniform (hω : form.IsSymplectic) (reverse : Bool) :
    ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (t q : ℝ), t ∈ Icc 0 1 → q ∈ Icc 0 1 →
      ∀ a b : M, |t-q| < δ → dist a b < δ →
      dist ((if reverse then chordFlow D t 0 else chordFlow D 0 t) a)
        ((if reverse then chordFlow D q 0 else chordFlow D 0 q) b) < η := by
  intro η hη
  let f (z : ℝ × M) := (if reverse then chordFlow D z.1 0 else chordFlow D 0 z.1) z.2
  have hf : Continuous f := by
    cases reverse
    · exact (chordFlow_contMDiff D hω.isNondegenerate).continuous.comp
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
    · exact (chordFlow_contMDiff D hω.isNondegenerate).continuous.comp
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  have hc : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hf.continuousOn) η hη
  refine ⟨δ,hδ,fun t q ht hq a b hTime hPt ↦ ?_⟩
  apply hu (x := (t,a)) (y := (q,b)) ⟨ht,mem_univ _⟩ ⟨hq,mem_univ _⟩
  rw [Prod.dist_eq,Real.dist_eq]
  exact max_lt hTime hPt

theorem actualBoundaryUnit_time (upper : Bool) (s : ℝ) (z : ℂ) :
    (boundaryAffine upper s 1 z).im = if upper then 1 - z.im else z.im := by
  cases upper <;> simp [boundaryAffine]

theorem actualBoundaryUnit_time_close (upper : Bool) (s : ℝ) (z w : ℂ) :
    |(boundaryAffine upper s 1 z).im - (boundaryAffine upper s 1 w).im| ≤ ‖z‖ + ‖w‖ := by
  rw [actualBoundaryUnit_time,actualBoundaryUnit_time]
  cases upper
  · change |z.im - w.im| ≤ _
    exact (abs_sub _ _).trans (add_le_add (abs_im_le_norm _) (abs_im_le_norm _))
  · change |(1-z.im) - (1-w.im)| ≤ _
    rw [show (1-z.im)-(1-w.im)=w.im-z.im by ring]
    simpa only [add_comm] using
      (abs_sub w.im z.im).trans (add_le_add (abs_im_le_norm w) (abs_im_le_norm z))

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.actualBoundaryFlow_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.actualBoundaryFlow_uniform

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.actualBoundaryUnit_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.actualBoundaryUnit_time

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.actualBoundaryUnit_time_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.actualBoundaryUnit_time_close
