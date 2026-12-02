module

public import JainFirst.Pairwise.IncomingPlanarArcs
public import JainFirst.Pairwise.NativeEdgePolarCompletion

@[expose] public noncomputable section

open TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.GraphTrace

/-- The actual exterior planar arc times the full antidiagonal is a native
Lagrangian embedding, including both poles. -/
theorem incomingPlanarCaps_isLagrangianEmbedding {R : ℝ} (hR : 0 < R)
    (κ : ℝ) {ν : ℂ} (hν : ν ≠ 0) :
    nativeLiftedCollarNondegenerate.IsLagrangianEmbedding
      (𝓘(ℝ).prod (𝓡 2))
      (EdgeCircleLift.polarArc (incomingPlanarArc R κ ν)) :=
  EdgeCircleLift.polarArc_isLagrangianEmbedding
    (incomingPlanarArc_isSmoothEmbedding hR κ hν)

/-- The constructed polar product and nonpolar bundle have exactly the
same map on the whole punctured cap. -/
theorem incomingPlanarCaps_nonpolar_overlap (R κ : ℝ) (ν : ℂ)
    (q : ℝ) (h : SphereCylinder.heightDomain) (v : Circle) :
    EdgeCircleLift.polarArc (incomingPlanarArc R κ ν)
      (q, SphereCylinder.point (EdgeCircleLift.negHeight h) v) =
      (incomingPlanarArc R κ ν q, EdgeCircleLift.nativeCircleBundle ((h, -1), v)) :=
  EdgeCircleLift.polarArc_nonpolar_overlap (incomingPlanarArc R κ ν) q h v

end JainFirst.Pairwise.GraphTrace
