module

public import JainFirst.HigherConvergenceCharts
public import JainFirst.HigherConvergenceDisc
public import JainFirst.HigherConvergenceModel

/-!
# Higher convergence interfaces for minimal-disc compactness

The checked calculus theorem
`JainFirst.Floer.higher_convergence_of_reparametrized_discs_of_local_bounds`
has exactly the chart-derivative conclusion of the minimal-disc `hsmooth` input. Its open
analytic premise is eventual boundedness of every canonical chart jet on a relative
neighbourhood of each point in the limit chart. The constants and thresholds may depend
on the derivative order and point. Local eventual smoothness and localization to common
charts are proved from the given closed-disc uniform convergence.

For `hjet`, the theorem
`equicontinuousWithinAt_embedded_derivatives_of_moving_adapted_coordinates`
in `JainFirst.HigherConvergence` transfers the first-derivative bound into adapted coordinates
and transfers equicontinuity
back to the fixed embedding. The converging adapted charts and convergence of their
coordinate fields are also proved. Instantiating the moving-coordinate hypotheses on
common embedded neighbourhoods, transporting through a Cayley source chart, and restoring
the original punctured closed-disc domain are still required to discharge the global
boundary premise of `CompactnessG3dDiscLimit`.

No uniform higher-order elliptic estimate is asserted here. The integrated interior and
boundary bootstraps prove regularity of individual solutions, whereas the remaining
`hsmooth` premise requires estimates uniform over the converging sequence.
-/

public noncomputable section
