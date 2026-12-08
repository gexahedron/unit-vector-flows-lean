module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.PreglueCore
import all JainFirst.StripBubble3Boundary

/-! The two core profiles refer to the same actual mark and source dilation:
on a fixed rescaled half-ball their literal native comparison tends to zero. -/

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
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {D : StripData form} {L₀ L₁ : Set M} {x : HamiltonianChord D L₀ L₁}
  {upper : Bool}

theorem nativeRescaledCoreCompare
    (hω : form.IsSymplectic) (d : AttachedDisc x upper) (u : ℕ → Strip D x x)
    (s : ℝ) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hActual : TendstoLocallyUniformlyOn
      (fun n z ↦ (u n).complexMap (boundaryAffine upper s (ε n) z))
      (fun z ↦ d.disc ((d.mark : ℂ) * standardCayley z)) atTop upperHalfPlane) (R : ℝ) :
    ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ z ∈ upperHalfPlane ∩ closedBall (0 : ℂ) R,
      dist (stripMap (u n).map (rescaledPoint upper s (ε n) z))
        (stripMap (compactifiedMap hω.isNondegenerate d s (hε n))
          (rescaledPoint upper s (ε n) z)) < η := by
  intro η hη
  let K := upperHalfPlane ∩ closedBall (0 : ℂ) R
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
    ((isClosed_le continuous_const continuous_im).inter isClosed_closedBall) inter_subset_right
  have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    (hActual.mono (show K ⊆ upperHalfPlane from inter_subset_left))
  have hA := Metric.tendstoUniformlyOn_iff.1 hU (η / 2) (by linarith)
  have hP := Metric.tendstoUniformlyOn_iff.1
    (nativePreglueRescaledCoreUniform hω d s hε hε₀ (R := R)) (η / 2) (by linarith)
  filter_upwards [hA, hP] with n hnA hnP z hz
  have hpoint : ((boundaryAffine upper s (ε n) z).re, (boundaryAffine upper s (ε n) z).im)
      = rescaledPoint upper s (ε n) z := by
    cases upper <;> simp [boundaryAffine, rescaledPoint]
  have hA' := hnA z hz
  change dist (d.disc ((d.mark : ℂ) * standardCayley z))
    (stripMap (u n).map ((boundaryAffine upper s (ε n) z).re,
        (boundaryAffine upper s (ε n) z).im)) < η / 2 at hA'
  rw [hpoint] at hA'
  exact (dist_triangle _ (d.disc ((d.mark : ℂ) * standardCayley z)) _).trans_lt
    (by rw [dist_comm (stripMap (u n).map _)]; linarith [hnP z hz])

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.nativeRescaledCoreCompare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.nativeRescaledCoreCompare
