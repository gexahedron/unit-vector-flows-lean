module

public import JainFirst.Pairwise.TrineHeightCriticalChartTransportStrip
public import JainFirst.ChordFlowConcentrationDensity
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Original physical energy in the homogeneous boundary chart

The inverse Hamiltonian flow gives the actual homogeneous strip. Its
closed half-plane area is integrable on compact windows and its integral
is exactly the original strip's energy on the literal source footprint.
The original strip is allowed to have a nonzero Hamiltonian.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- The literal area of the homogeneous map is continuous up to the
selected real edge on a unit source window. -/
theorem chordFlowStraightened_boundaryAffine_unit_area_continuousOn
    (hω : form.IsSymplectic) (u : Strip D input output) (upper : Bool) (s : ℝ) :
    ContinuousOn (boundaryAreaDensity form
      ((chordFlowStraightenedStrip hω u).complexMap ∘ boundaryAffine upper s 1)
      boundaryHalfPlane) (boundaryHalfPlane ∩ ball 0 1) := by
  let S := boundaryHalfPlane ∩ ball (0 : ℂ) 1
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter isOpen_ball
  have hm : MapsTo (boundaryAffine upper s 1) S complexStrip := fun z hz ↦
    boundaryAffine_mem_strip upper s zero_le_one (by norm_num)
      ⟨hz.1, ball_subset_closedBall hz.2⟩
  have hg : ContDiff ℝ 1 (boundaryAffine upper s 1) := by
    cases upper
    · change ContDiff ℝ 1 (fun z : ℂ ↦ (s : ℂ) + (1 : ℂ) * z)
      fun_prop
    · change ContDiff ℝ 1 (fun z : ℂ ↦ (s : ℂ) + Complex.I - (1 : ℂ) * z)
      fun_prop
  have hu : ContMDiffOn 𝓘(ℝ, ℂ) I 1
      ((chordFlowStraightenedStrip hω u).complexMap ∘ boundaryAffine upper s 1) S :=
    ((chordFlowStraightenedStrip hω u).complexMap_smooth.of_le (by simp)).comp
      (contMDiffOn_iff_contDiffOn.2 hg.contDiffOn) hm
  exact (StableExtraction.continuousOn_boundaryAreaDensity form hS hu).congr
    fun z hz ↦ by simp only [boundaryAreaDensity, S,
      mfderivWithin_inter (isOpen_ball.mem_nhds hz.2)]

/-- Compact physical source windows have integrable homogeneous area,
including their closed real edge. -/
theorem chordFlowStraightened_boundaryAffine_unit_area_integrableOn
    (hω : form.IsSymplectic) (u : Strip D input output) (upper : Bool) (s : ℝ)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ boundaryHalfPlane ∩ ball 0 1) :
    IntegrableOn (boundaryAreaDensity form
      ((chordFlowStraightenedStrip hω u).complexMap ∘ boundaryAffine upper s 1)
      boundaryHalfPlane) K :=
  ((chordFlowStraightened_boundaryAffine_unit_area_continuousOn hω u upper s).mono hKS).integrableOn_compact hK

/-- Homogeneous boundary area agrees almost everywhere with the original
Hamiltonian strip's density, before any choice of target chart. -/
theorem chordFlowStraightened_boundaryAffine_unit_area_ae
    (hω : form.IsSymplectic) (u : Strip D input output) (upper : Bool) (s : ℝ)
    {r : ℝ} (hr : r < 1) :
    ∀ᵐ z ∂volume.restrict (boundaryHalfPlane ∩ closedBall 0 r),
      boundaryAreaDensity form
        ((chordFlowStraightenedStrip hω u).complexMap ∘ boundaryAffine upper s 1)
        boundaryHalfPlane z = u.complexDensity (boundaryAffine upper s 1 z) := by
  have h := boundaryAffine_areaDensity_ae (chordFlowStraightenedStrip hω u)
    (fun _ _ ↦ rfl) upper s (ε := 1) (R := r) zero_lt_one (by simpa using hr)
  rw [chordFlowStraightenedStrip_complexDensity hω u] at h
  simpa only [one_pow, one_mul] using h

/-- The homogeneous boundary area of every measurable window is exactly
the original energy of its actual affine footprint. -/
theorem chordFlowStraightened_boundaryAffine_unit_area_integral
    (hω : form.IsSymplectic) (u : Strip D input output) (upper : Bool) (s : ℝ)
    {r : ℝ} (hr : r < 1) {K : Set ℂ} (hK : MeasurableSet K)
    (hKS : K ⊆ boundaryHalfPlane ∩ closedBall 0 r) :
    (∫ z in K, boundaryAreaDensity form
      ((chordFlowStraightenedStrip hω u).complexMap ∘ boundaryAffine upper s 1)
      boundaryHalfPlane z) =
      ∫ z in boundaryAffine upper s 1 '' K, u.complexDensity z := by
  calc
    _ = ∫ z in K, u.complexDensity (boundaryAffine upper s 1 z) :=
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hKS
        (chordFlowStraightened_boundaryAffine_unit_area_ae hω u upper s hr))
    _ = _ := by
      simpa only [one_pow, one_mul] using
        (integral_boundaryAffine_density upper s zero_lt_one hK u).symm

/-- The chart's area integrand reads the original Hamiltonian density
after the actual inverse-flow straightening, with no energy assumption. -/
theorem chordFlowStraightened_boundaryAffine_unit_chart_areaDensity_ae
    (hω : form.IsSymplectic) (u : Strip D input output)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (upper : Bool) (s : ℝ)
    {r R : ℝ} (hrR : r < R) (hR : R < 1)
    (huψ : MapsTo ((chordFlowStraightenedStrip hω u).complexMap ∘ boundaryAffine upper s 1)
      (boundaryHalfPlane ∩ ball 0 R) ψ.source) :
    ∀ᵐ z ∂volume.restrict (boundaryHalfPlane ∩ closedBall 0 r),
      boundaryChartForm form ψ
        (ψ ((chordFlowStraightenedStrip hω u).complexMap (boundaryAffine upper s 1 z)))
        ![fderivWithin ℝ (ψ ∘ (chordFlowStraightenedStrip hω u).complexMap ∘
            boundaryAffine upper s 1) boundaryHalfPlane z 1,
          fderivWithin ℝ (ψ ∘ (chordFlowStraightenedStrip hω u).complexMap ∘
            boundaryAffine upper s 1) boundaryHalfPlane z Complex.I] =
        u.complexDensity (boundaryAffine upper s 1 z) := by
  have h := (chordFlowStraightenedStrip hω u).boundaryAffine_unit_chart_areaDensity_ae
    (fun _ _ ↦ rfl) ψ upper s hrR hR huψ
  rw [chordFlowStraightenedStrip_complexDensity hω u] at h
  exact h

end JainFirst.Floer.V4
