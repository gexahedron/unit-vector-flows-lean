# Independent review: the identity collar is a direct IFT application

## Provenance and decision

Reconstructed from the completed review against main `188fe6093c418124f56034e20da6e59f71b024e6`, after the host reset. Accept retirement of `continuation-homotopies--identity-collar` as an application of the existing parameterized implicit-function theorem to its unchanged original inputs.

At that baseline `continuation-analysis--identity-face-regularity` is **Conditional**, with `parameter-sections` as its sole original Open immediate premise. Its accepted derivative theorem does not justify promoting that node to Proved. Retiring the collar preserves that Conditional status and the complete native section-realization work.

## Original contract and dependencies

For every native solution `u0` of `H_0 = ofStripData A` with fixed-parameter index zero, the target requires a continuous family `tau -> u_tau`, `0 <= tau < epsilon`, of native index-zero solutions with the same complete endpoints. The graph `tau -> (tau,u_tau)` must be a homeomorphism onto a neighborhood of `(0,u0)` in the original parametric solution space.

Its existing prerequisites are identity-face regularity, parameter sections and parameter Fredholmness. Its only current direct consumer is `capped-weights--continuation-parameter-class-addition`.

## Same-section implicit-function proof

Retain the original local chart at `(0,u0)`, the same state completion, frame, weight, physical map, complete endpoints, stationary starting track and chosen relative parameter `c*`. Freeze `c*`. The original state derivative is onto by identity-face regularity and Fredholm of index zero by the stated index hypothesis and original Fredholm attachment. Its kernel is zero; the Banach open-mapping theorem makes it a continuous linear isomorphism.

Apply the parameterized implicit-function theorem to that same joint section, with the geometric neck as parameter and the original state as unknown. Its local zero graph is unique among all zeros in an open product neighborhood, smooth in the parameter and equal to the given zero at the base point. Continuity of the derivative and openness of invertibility let the neighborhood be reduced until every nearby state derivative remains invertible. Thus the recovered states retain index zero.

The original jointly open native zero homeomorphism transports the graph to native solutions while preserving the literal physical map and parameter. Its inverse on that graph is the original parameter projection, hence continuous. Coverage of the original native neighborhood is part of `native-local-zeros` and `parameter-sections`; it is not replaced by zero recognition on a supplied compact subset.

Intersect with nonnegative tau and shrink to `[0,epsilon)`. This is the requested half-interval homeomorphism onto a relative native neighborhood. No stationary classification or weight calculation is needed for this step; those remain downstream in the identity-face count.

## Boundary smoothness was already supplied in the original scope

The current parameter-section contract explicitly retains local native correspondence and relative boundary charts. The inspected actual section source gives the ambient parameter scope even more directly:

`NativeRelativeContinuationSectionMovingAttachment.movingRelative_nativeContinuationSection_at_reference` uses

`Parameter = R × (HilbertParameters × HilbertParameters)`

and asserts joint `ContDiffOn` on `C.tube.region × univ`. The original residual is therefore already formulated with the ambient real parameter needed by ordinary IFT at zero. Its completed/native recovery and neighborhood coverage remain the original Open realization duty; the collar cannot be claimed before it is discharged.

The actual `NativeRelativeContinuationMovingRelative.translatedData` is defined for all real necks. `NativeRelativeContinuationScale.relativeScale` is globally smooth and zero for nonpositive necks. These facts support the existing ambient-parameter formulation; they do not substitute for the full moving-boundary section realization.

The generic APIs are already used in this project. `JainFirst/Analysis/SmoothQuotientOverlapPhase.lean` applies `ContDiffAt.implicitFunction`, its base-point value, its smoothness, the eventual zero equation and `eventually_apply_eq_iff_implicitFunction`. `JainFirst/Analysis/SmoothRegionalPhaseFixing.lean` uses `exists_isOpen_contDiffOn_implicitFunction` to choose an open smooth graph neighborhood. The state/parameter arrangement here changes only by a product permutation.

## Accounting

Archive the complete old collar record. Substitute its original three prerequisites at the raw parameter-class-addition consumer, keeping all surviving ancestors and the one selected `c*`. Preserve the exact statuses and hypotheses of identity-face regularity, parameter sections and parameter Fredholmness. This is one fewer Open action with no new action and no Conditional promotion. No new Lean compilation is claimed.
