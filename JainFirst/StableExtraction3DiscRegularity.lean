module

public import JainFirst.StableExtraction3BoundaryRegularity
public import JainFirst.StableExtraction3Cayley
public import JainFirst.StableExtraction2HalfPlane

import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Smoothness of a global C¹ disc limit

At a point of the unit circle a fixed Cayley chart turns the disc into a closed
half-plane. The local boundary bootstrap applies to the C¹ limit, and the inverse
chart transfers its smoothness back to the original closed disc.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm Iₘ M} {hω : form.IsNondegenerate} {j : N → M}

/-- A C¹ disc satisfying the equation up to the boundary and with Lagrangian
boundary trace is smooth on the closed disc. This is regularity of one limit,
with no uniform estimate for a family asserted. -/
theorem contMDiffOn_closedDisc_of_contMDiffOn_one
    (hL : hω.IsLagrangianEmbedding I' j) {J : SmoothAlmostComplexStructure Iₘ M}
    (hJ : form.Tames J) {v : ℂ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) Iₘ 1 v Floer.closedDisc)
    (hcr : ∀ z ∈ Floer.closedDisc,
      mfderivWithin 𝓘(ℝ, ℂ) Iₘ v Floer.closedDisc z I =
        J (v z) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ v Floer.closedDisc z (1 : ℂ)))
    (hvL : MapsTo v Floer.discBoundary (range j)) :
    ContMDiffOn 𝓘(ℝ, ℂ) Iₘ ∞ v Floer.closedDisc := by
  have hD : UniqueDiffOn ℝ Floer.closedDisc := uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [interior_closedBall _ one_ne_zero]
    exact nonempty_ball.2 one_pos)
  intro x hx
  by_cases hxi : x ∈ Floer.openDisc
  · have hsm := Floer.contMDiffOn_of_contMDiffOn_one_of_discEquation
      (I := Iₘ) (v := v) J isOpen_ball (hv.mono ball_subset_closedBall) (fun z hz ↦ by
        have hn : Floer.closedDisc ∈ 𝓝 z :=
          mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
        simpa only [mfderivWithin_of_mem_nhds hn] using hcr z (ball_subset_closedBall hz))
    exact (hsm.contMDiffAt (isOpen_ball.mem_nhds hxi)).contMDiffWithinAt
  · have hxn : ‖x‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hx)
      (le_of_not_gt fun h ↦ hxi (mem_ball_zero_iff.2 h))
    have hxne : x ≠ 0 := norm_ne_zero_iff.1 (hxn.symm ▸ one_ne_zero)
    let g := halfPlaneRescale x 1
    let c (z : ℂ) := I * (x - z) / (x + z)
    have hgm : MapsTo g boundaryHalfPlane Floer.closedDisc :=
      mapsTo_halfPlaneRescale hxn (by norm_num)
    have hgs : ContMDiffOn 𝓘(ℝ, ℂ) Iₘ 1 (v ∘ g) boundaryHalfPlane :=
      hv.comp ((contDiffOn_halfPlaneRescale (by norm_num : (0 : ℝ) ≤ 1)).of_le
        (by simp)).contMDiffOn hgm
    have hgc (z : ℂ) (hz : z ∈ boundaryHalfPlane) :
        mfderivWithin 𝓘(ℝ, ℂ) Iₘ (v ∘ g) boundaryHalfPlane z I =
          J ((v ∘ g) z) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ (v ∘ g) boundaryHalfPlane z (1 : ℂ)) :=
      cauchyRiemann_comp_complex ((uniqueDiffOn_setOfPred_le_im 0) z hz) hgm
        (hasDerivAt_halfPlaneRescale (by norm_num : (0 : ℝ) ≤ 1) hz).differentiableAt
        (hv.mdifferentiableOn one_ne_zero _ (hgm hz)) (hcr _ (hgm hz))
    have hgl (z : ℂ) (hz : z.im = 0) : (v ∘ g) z ∈ range j :=
      hvL (halfPlaneRescale_mem_discBoundary hxn hz)
    have hsm := contMDiffOn_of_contMDiffOn_one_lagrangian_halfPlane hL hJ isOpen_univ
      (by simpa only [inter_univ] using hgs) (fun z hz ↦ hgc z hz.1) (fun z _ ↦ hgl z)
    simp only [inter_univ] at hsm
    have hcx : x + x ≠ 0 := by
      simpa only [two_mul] using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hxne
    have hcA : AnalyticAt ℂ c x :=
      (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).div
        (analyticAt_const.add analyticAt_id) hcx
    have hcsm : ContDiffAt ℝ ∞ c x := (hcA.restrictScalars (𝕜 := ℝ)).contDiffAt
    have hcm : MapsTo c Floer.closedDisc boundaryHalfPlane := fun z hz ↦
      im_I_mul_sub_div_add_nonneg ((mem_closedBall_zero_iff.1 hz).trans hxn.ge)
    have hcomp := (hsm (c x) (hcm hx)).comp x hcsm.contMDiffAt.contMDiffWithinAt hcm
    have heq : ∀ᶠ z in 𝓝[Floer.closedDisc] x, g (c z) = z := by
      filter_upwards [nhdsWithin_le_nhds
        ((continuous_const.add continuous_id).continuousAt.eventually_ne hcx)] with z hz
      have hzn : x + z ≠ 0 := by simpa only [Pi.add_apply, id_eq] using hz
      simpa only [g, halfPlaneRescale, ofReal_one, one_mul, c] using
        mul_I_sub_I_mul_sub_div_add_div_add_I hxne hzn
    exact hcomp.congr_of_eventuallyEq_of_mem
      (heq.mono fun z hz ↦ (congrArg v hz).symm) hx

end JainFirst.StableExtraction
