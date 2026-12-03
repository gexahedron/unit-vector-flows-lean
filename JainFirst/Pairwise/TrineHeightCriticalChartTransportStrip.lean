module

public import JainFirst.Pairwise.TrineHeightCriticalChartTransport
import all JainFirst.StripBubble3Boundary
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Actual native strips in a boundary chart

Unit boundary coordinates preserve the original zero-Hamiltonian strip
equation at its actual time. Its source-dependent chart equation and area
identity hold with the literal closed half-plane derivatives. The area
agrees almost everywhere with the original physical density.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- Source-dependent chart equation for either edge of an actual native
zero-Hamiltonian strip, with exact symplectic area transport. -/
theorem Strip.boundaryAffine_unit_chart_transport (u : Strip D input output)
    (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (upper : Bool) (s : ℝ)
    {O : Set ℂ} (hO : IsOpen O) (hO₁ : O ⊆ ball (0 : ℂ) 1)
    (huψ : MapsTo (u.complexMap ∘ boundaryAffine upper s 1)
      (boundaryHalfPlane ∩ O) ψ.source) :
    ContDiffOn ℝ 3 (ψ ∘ u.complexMap ∘ boundaryAffine upper s 1)
      (boundaryHalfPlane ∩ O) ∧ ∀ z ∈ boundaryHalfPlane ∩ O,
      fderivWithin ℝ (ψ ∘ u.complexMap ∘ boundaryAffine upper s 1) boundaryHalfPlane z Complex.I =
        (D.complexStructure.freezeSmooth (boundaryAffine upper s 1 z).im).chartPushforward
          ψ.toOpenPartialHomeomorph (ψ (u.complexMap (boundaryAffine upper s 1 z)))
          (fderivWithin ℝ (ψ ∘ u.complexMap ∘ boundaryAffine upper s 1) boundaryHalfPlane z 1) ∧
      boundaryAreaDensity form (u.complexMap ∘ boundaryAffine upper s 1) boundaryHalfPlane z =
        boundaryChartForm form ψ (ψ (u.complexMap (boundaryAffine upper s 1 z)))
          ![fderivWithin ℝ (ψ ∘ u.complexMap ∘ boundaryAffine upper s 1) boundaryHalfPlane z 1,
            fderivWithin ℝ (ψ ∘ u.complexMap ∘ boundaryAffine upper s 1) boundaryHalfPlane z Complex.I] := by
  let S := boundaryHalfPlane ∩ O
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter hO
  have hm : MapsTo (boundaryAffine upper s 1) S complexStrip := fun z hz ↦
    boundaryAffine_mem_strip upper s zero_le_one (by norm_num)
      ⟨hz.1, ball_subset_closedBall (hO₁ hz.2)⟩
  have hg : ContDiff ℝ 3 (boundaryAffine upper s 1) := by
    cases upper
    · change ContDiff ℝ 3 (fun z : ℂ ↦ (s : ℂ) + (1 : ℂ) * z)
      fun_prop
    · change ContDiff ℝ 3 (fun z : ℂ ↦ (s : ℂ) + Complex.I - (1 : ℂ) * z)
      fun_prop
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) I 3 (u.complexMap ∘ boundaryAffine upper s 1) S :=
    (u.complexMap_smooth.of_le (by simp)).comp
      (contMDiffOn_iff_contDiffOn.2 hg.contDiffOn) hm
  apply sourceDependent_lagrangianBoundaryChart_halfPlane_transport form
    (fun z ↦ D.complexStructure.freezeSmooth (boundaryAffine upper s 1 z).im) ψ hO hsm huψ
  intro z hz
  have h := u.complexMap_comp_equationWithin hH hz (hS z hz) hm
    (hasDerivAt_boundaryAffine upper s 1 z).differentiableAt
  simpa only [S, mfderivWithin_inter (hO.mem_nhds hz.2)] using h

/-- On each closed smaller source window, the transported chart area is
the original physical strip density almost everywhere. In particular no
new energy is introduced by the unit boundary coordinate. -/
theorem Strip.boundaryAffine_unit_chart_areaDensity_ae (u : Strip D input output)
    (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (upper : Bool) (s : ℝ)
    {r R : ℝ} (hrR : r < R) (hR : R < 1)
    (huψ : MapsTo (u.complexMap ∘ boundaryAffine upper s 1)
      (boundaryHalfPlane ∩ ball 0 R) ψ.source) :
    ∀ᵐ z ∂volume.restrict (boundaryHalfPlane ∩ closedBall 0 r),
      boundaryChartForm form ψ (ψ (u.complexMap (boundaryAffine upper s 1 z)))
        ![fderivWithin ℝ (ψ ∘ u.complexMap ∘ boundaryAffine upper s 1) boundaryHalfPlane z 1,
          fderivWithin ℝ (ψ ∘ u.complexMap ∘ boundaryAffine upper s 1) boundaryHalfPlane z Complex.I] =
        u.complexDensity (boundaryAffine upper s 1 z) := by
  have htrans := (u.boundaryAffine_unit_chart_transport hH ψ upper s isOpen_ball
    (ball_subset_ball hR.le) huψ).2
  have harea := boundaryAffine_areaDensity_ae u hH upper s (ε := 1) (R := r)
    zero_lt_one (by simpa only [one_mul] using hrR.trans hR)
  have hmeas : MeasurableSet (boundaryHalfPlane ∩ closedBall (0 : ℂ) r) :=
    (isClosed_le continuous_const continuous_im).measurableSet.inter measurableSet_closedBall
  filter_upwards [harea, ae_restrict_mem hmeas] with z harea hz
  have hzO : z ∈ boundaryHalfPlane ∩ ball 0 R :=
    ⟨hz.1, closedBall_subset_ball hrR hz.2⟩
  exact (htrans z hzO).2.symm.trans (by simpa only [one_pow, one_mul] using harea)

end JainFirst.Floer
