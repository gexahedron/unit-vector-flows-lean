module

public import JainFirst.Pairwise.PlanarHorizontalRays
public import JainFirst.Pairwise.NativeEdgePolarCompletion

@[expose] public noncomputable section

open TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.GraphTrace

/-- The unit rotation used in the explicit trace. -/
def horizontalTraceRotation : ℂ := ⟨-1 / Real.sqrt 2, 1 / Real.sqrt 2⟩

theorem horizontalTraceRotation_im_pos : 0 < horizontalTraceRotation.im := by
  change 0 < (1 : ℝ) / Real.sqrt 2
  positivity

theorem horizontalTraceRotation_re :
    horizontalTraceRotation.re = -horizontalTraceRotation.im := by
  change (-1 : ℝ) / Real.sqrt 2 = -(1 / Real.sqrt 2)
  ring

theorem horizontalTraceRotation_normSq : Complex.normSq horizontalTraceRotation = 1 := by
  have hs : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [Complex.normSq_apply, horizontalTraceRotation]
  field_simp
  nlinarith

theorem horizontalTraceRotation_ne_zero : horizontalTraceRotation ≠ 0 := by
  intro h
  have hi := horizontalTraceRotation_im_pos
  rw [h] at hi
  exact (lt_irrefl (0 : ℝ)) hi

/-- The completed planar arcs times the full antidiagonal are native
Lagrangian embeddings, including the poles and horizontal ends. -/
theorem horizontalPlanarCaps_isLagrangianEmbedding {R : ℝ} (hR : 0 < R)
    (κ : ℝ) {ν : ℂ} (hν : ν ≠ 0) :
    nativeLiftedCollarNondegenerate.IsLagrangianEmbedding
      (𝓘(ℝ).prod (𝓡 2))
      (EdgeCircleLift.polarArc (horizontalPlanarArc R κ ν)) :=
  EdgeCircleLift.polarArc_isLagrangianEmbedding
    (horizontalPlanarArc_isSmoothEmbedding hR κ hν)

theorem horizontalPlanarCaps_isProperMap {R : ℝ} (hR : 0 < R)
    (κ : ℝ) {ν : ℂ} (hν : ν ≠ 0) :
    IsProperMap (EdgeCircleLift.polarArc (horizontalPlanarArc R κ ν)) := by
  have hc := (horizontalPlanarCaps_isLagrangianEmbedding hR κ hν).isImmersion.contMDiff.continuous
  apply isProperMap_of_comp_of_t2 hc
    (show Continuous (fun z : ℂ × (UnitSphere × UnitSphere) => (z.1, z.2.2)) by fun_prop)
  have he : (fun z : ℂ × (UnitSphere × UnitSphere) => (z.1, z.2.2)) ∘
      EdgeCircleLift.polarArc (horizontalPlanarArc R κ ν) =
      Prod.map (horizontalPlanarArc R κ ν) id := rfl
  rw [he]
  exact (horizontalPlanarArc_isProperMap hR κ hν).prodMap isProperMap_id

theorem horizontalPlanarCaps_isClosedEmbedding {R : ℝ} (hR : 0 < R)
    (κ : ℝ) {ν : ℂ} (hν : ν ≠ 0) :
    Topology.IsClosedEmbedding (EdgeCircleLift.polarArc (horizontalPlanarArc R κ ν)) :=
  Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (horizontalPlanarCaps_isLagrangianEmbedding hR κ hν).isImmersion.contMDiff.continuous
    (horizontalPlanarCaps_isLagrangianEmbedding hR κ hν).isSmoothEmbedding.isEmbedding.injective
    (horizontalPlanarCaps_isProperMap hR κ hν).isClosedMap

theorem horizontalPlanarCaps_nonpolar_overlap (R κ : ℝ) (ν : ℂ)
    (q : ℝ) (h : SphereCylinder.heightDomain) (v : Circle) :
    EdgeCircleLift.polarArc (horizontalPlanarArc R κ ν)
      (q, SphereCylinder.point (EdgeCircleLift.negHeight h) v) =
      (horizontalPlanarArc R κ ν q, EdgeCircleLift.nativeCircleBundle ((h, -1), v)) :=
  EdgeCircleLift.polarArc_nonpolar_overlap (horizontalPlanarArc R κ ν) q h v

theorem horizontalPlanarCaps_unchanged {R : ℝ} (hR : 0 < R)
    (κ : ℝ) (ν : ℂ) (q : ℝ) (hq : |q| ≤ 3 * R) (b : UnitSphere) :
    EdgeCircleLift.polarArc (horizontalPlanarArc R κ ν) (q, b) =
      EdgeCircleLift.polarArc (incomingPlanarArc R κ ν) (q, b) := by
  unfold EdgeCircleLift.polarArc
  rw [horizontalPlanarArc_unchanged hR κ ν q hq]

theorem horizontalPlanarCaps_outgoing {R : ℝ} (hR : 0 < R)
    (κ : ℝ) {ν : ℂ} (hν : ν.re = -ν.im) (q : ℝ) (hq : q < -5 * R)
    (b : UnitSphere) :
    EdgeCircleLift.polarArc (horizontalPlanarArc R κ ν) (q, b) =
      ((⟨-ν.im * (2 * q + 4 * R), -4 * R * ν.im⟩ : ℂ), -b, b) := by
  change (horizontalPlanarArc R κ ν q, -b, b) = _
  rw [horizontalPlanarArc_outgoing_coordinates hR κ hν q hq]

theorem horizontalPlanarCaps_incoming {R : ℝ} (hR : 0 < R)
    (κ : ℝ) {ν : ℂ} (hν : ν.re = -ν.im) (q : ℝ) (hq : 5 * R < q)
    (b : UnitSphere) :
    EdgeCircleLift.polarArc (horizontalPlanarArc R κ ν) (q, b) =
      ((⟨-ν.im * (2 * q - 4 * R * (κ + 1)), 4 * R * (κ + 1) * ν.im⟩ : ℂ), -b, b) := by
  change (horizontalPlanarArc R κ ν q, -b, b) = _
  rw [horizontalPlanarArc_incoming_coordinates hR κ hν q hq]

end JainFirst.Pairwise.GraphTrace
