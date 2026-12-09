module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.AnnularArea

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.AffineCapture
public import JainFirst.StripBubble4Area
public import JainFirst.ChordFlowConcentrationDensity
import all JainFirst.StripBubble3Boundary

/-! The area on the real insertion neck is the energy of the original
source strip on the corresponding complementary annulus. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- Actual positive and negative oriented boundary insertions have the
same radial norm in the physical source. -/
theorem annularAreaSmall_of_originalCapture
    (hω : form.IsSymplectic) (u : ℕ → Strip D input output)
    (upper : Bool) (s : ℝ) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hCapture : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ S : Set ℂ,
      S ⊆ (closedBall (boundaryAffine upper s 1 0) (ε n * R))ᶜ →
      (∫ z in S,(u n).complexDensity z) < η) :
    ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ a b : ℝ,
      2 * ε n * R ≤ a → b < 1 →
      let S : Set ℂ := {z | 0 ≤ z.im ∧ a ≤ ‖z‖ ∧ ‖z‖ ≤ b}
      (∫ z in S, boundaryAreaDensity form
        ((chordFlowStraightenedStrip hω (u n)).complexMap ∘ boundaryAffine upper s 1)
        boundaryHalfPlane z) < η := by
  intro η hη
  obtain ⟨R,hR,h⟩ := hCapture η hη
  refine ⟨R,hR,?_⟩
  filter_upwards [h] with n hn a b ha hb
  let S : Set ℂ := {z | 0 ≤ z.im ∧ a ≤ ‖z‖ ∧ ‖z‖ ≤ b}
  have hSc : IsClosed S := (isClosed_le continuous_const continuous_im).inter
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
  have hSub : S ⊆ boundaryHalfPlane ∩ closedBall 0 b :=
    fun z hz ↦ ⟨hz.1, mem_closedBall_zero_iff.2 hz.2.2⟩
  change (∫ z in S, _) < η
  have hAE := boundaryAffine_areaDensity_ae (chordFlowStraightenedStrip hω (u n))
    (fun _ _ ↦ rfl) upper s (ε := 1) (R := b) zero_lt_one (by simpa only [one_mul] using hb)
  rw [chordFlowStraightenedStrip_complexDensity hω (u n)] at hAE
  have hArea : (∫ z in S, boundaryAreaDensity form
      ((chordFlowStraightenedStrip hω (u n)).complexMap ∘ boundaryAffine upper s 1)
      boundaryHalfPlane z) = ∫ z in boundaryAffine upper s 1 '' S, (u n).complexDensity z := by
    exact (integral_congr_ae (ae_mono (Measure.restrict_mono hSub le_rfl) hAE)).trans
      (integral_boundaryAffine_density upper s (ε := 1) zero_lt_one hSc.measurableSet (u n)).symm
  rw [hArea]
  apply hn
  rintro z ⟨w,hw,rfl⟩
  intro hz
  have H := mem_closedBall.1 hz
  rw [boundaryAffine_dist_same_node,abs_one,one_mul] at H
  exact (not_le_of_gt (mul_pos (hε n) hR : 0 < ε n * R)) (by
    linarith only [H,ha,hw.2.1])

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.annularAreaSmall_of_originalCapture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.annularAreaSmall_of_originalCapture
