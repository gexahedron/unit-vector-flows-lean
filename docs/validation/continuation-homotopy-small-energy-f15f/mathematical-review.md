# Independent mathematical and original-contract review

Reviewer: the `paper_audit` subagent in the f15f homotopy small-energy task.
This is a source and mathematical contract review. Compiler receipts and
exhaustive axiom checks are recorded separately; this note does not replace
those acceptance gates.

## The original family and the paper

The reviewed action is
`continuation-homotopies--parameter-small-energy`. Its hypothesis fixes the
selected relative direction `c` before choosing the threshold and derivative
constant. Uniformity is required over all nonnegative necks and all original
native strips, source centres and radii. It does not require uniformity over
an unbounded set of relative directions.

The manuscript's section on uniform curvature along the relative homotopies
uses the original affine parameters
`bfirst + relativeScale T • c.1` and
`bsecond + relativeScale T • c.2`. At finite positive neck, these are generally
different from the selected parameters `bfirst` and `bsecond`. The new exact
window identities retain the affine parameters. They do not replace them by
their limiting selected values. The relative multiplier lies in `[0,1]`, so
each one-way parameter lies in one compact affine segment. This agrees with
the manuscript and needs no paper correction.

## Every source centre is covered

For `T ≥ 1`, the left and right exact windows overlap. A centre at most
`1/2` uses the left window; a centre at least `1/2` uses the right window.
For every radius at most `1/4`, the whole relevant ball lies in that window.
The associated source translation preserves the original coefficient,
boundary-label, local-mass and ambient-derivative readings.

The resulting one-way centre can be arbitrarily far along the source.
Its homogeneous collars allow exact recentering into `[-1/4,5/4]`: both
the original local ball and its reference ball have the same autonomous
coefficients and the same original lower label. This also handles long
middle regions. It does not require the translated map to be a global
one-way continuation solution.

For `0 ≤ T ≤ 1`, the actual family is autonomous on the two common tails
outside `[-1,2]`. The same exact collar argument recentres every window
into `[-5/4,9/4]`. The two fixed source patches with offsets `0` and `1`
then put its centre in the central estimate's range. Thus four compact
families suffice, and their constants are chosen before the original neck
and strip. The final threshold is a minimum and the final constant a sum.

## Analytic reduction

The compact-family construction adjoins the frozen parameter `(a,0)` as a
constant complex coordinate. It contributes zero derivative and zero area.
The real line times each original Lagrangian is a fixed closed Lagrangian
label. Pointwise positivity on the compact carrier produces an open tame
neighborhood, and compactness produces the needed uniform bounds.

The reference quadratic form in `FamilyEnergyReference` removes the
Hamiltonian connection only in a positive denominator used for compact
domination. The actual numerator and original continuation density retain
the full Hamiltonian. For the longitudinal graph tangent, the original
equation makes that denominator exactly `1 + continuationRawDensity`.
No target small-energy estimate, uniform chart bound or uniform taming bound
is assumed as an input to the final theorem.

The retained wrapper `retained_homotopy_small_energy` uses the original
outgoing lower brane and fixed upper brane. Existing proper Lagrangian
embedding results provide their closedness and Lagrangian properties.
`translatedData_uniform_confinement` provides the same buffered compact
target region. The same retained data, selected family members, complete
chord paths, relative parameter and physical map occur in the conclusion.
The quantifier order places the fixed relative parameter before the
constants and all nonnegative necks afterwards.

## Source norm convention and Euclidean discs

The new theorem uses the repository's existing `ℝ × ℝ` product norm and
metric, as do `StripSmallEnergy` and `MovingSelectedGradient`. These local
balls are max-norm balls. The manuscript's Euclidean-disc formulation
follows by a fixed adjustment of the radius and constant.

For a Euclidean disc of radius `r`, take the inscribed max-norm ball of
radius `ρ = r / √2`. Then `ρ ≤ r ≤ 1/4`, and the max-norm ball lies in
the Euclidean disc. The original continuation density is nonnegative
almost everywhere on the closed strip, so its local mass satisfies

`ρ² + energy(max-ball ρ) ≤ r² + energy(Euclidean disc r)`.

The same smallness threshold therefore applies. Since `r² = 2ρ²`, the
max-source-norm derivative estimate yields the Euclidean-disc estimate
with constant `2C`, keeping the fixed ambient target norm. With that same
target norm, the Euclidean-source operator norm of the derivative is no
larger than its max-source-norm operator norm, because the Euclidean unit
ball lies inside the max-norm unit ball. If the manuscript also uses a
different norm on the finite-dimensional ambient target or derivative
space, its additional fixed norm-equivalence factor can be absorbed into
`C`. Thus no new geometric or analytic hypothesis is required. This
elementary norm conversion is explained here rather than asserted as an
additional compiled theorem in the current patch.
