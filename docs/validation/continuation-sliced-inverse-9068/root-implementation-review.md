# Independent review of the uniform and finite-family inverse results

## Scope and source identity

Reviewer: the `paper_audit` subagent, independently of the author of the two
modules below. The reviewer authored `Algebra.lean`, `TwoPatch.lean` and
`Splice.lean`; this report is **not** an independent review of those modules.
Their separate contribution review and executable audits remain required.

Reviewed exact source bytes:

| Source | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/ContinuationBreakingSlicedInverse/Uniform.lean` | `49d0d27c1999649dcdcfd3c96930c6e186dbcec3b17dd76a6f90b5d719d9b0eb` |
| `JainFirst/Unconditional/ContinuationBreakingSlicedInverse/Finite.lean` | `5327e23a8dc1ecd4cc5d20508453492cb3f9c953f18d63f65640ca299d3f2431` |

Assessment: **PASS for the stated supporting-theorem scope**. This is a
source-level mathematical and consumer review. Compiler receipts and the
exhaustive declaration/axiom audit are separate evidence.

## Mathematical findings

`ker_smul_phase` uses exactly the required nonzero scalar hypothesis. The
normalization changes the phase covector but leaves its literal kernel
unchanged. `isInvertible_prod_of_scaled_phase` composes with the explicit
inverse scalar map on the real target factor. It asserts no uniform norm
bound for that augmented inverse, which is essential when the scalar
depends exponentially on the neck.

`exists_onePhaseInverse_of_approximate_splice` first applies the established
Neumann correction to the displayed approximate splice. Its full inverse
has norm at most `2 * A`. The subsequent one-phase theorem uses the same
derivative, source norm, target norm and normalized physical covector. The
two smallness terms control the phase response and the residual of the
approximate column after the Neumann correction. The final estimate

```
(1 + 2 * (C + 2 * A) * B) * (2 * A)
```

follows from the supplied splice, phase and column bounds. The stated
bound `‖D.comp column‖ ≤ 1` is used when enlarging the column correction
constant. The result returns the original, unscaled phase kernel.

`exists_uniform_onePhaseInverse` retains heterogeneous types
`X i R` **and** `Y i R`; it assumes no identification between different
members or necks. The three scalar error functions converge to zero
uniformly over the member index through the quantified estimate. Their
common eventual bounds give one neck threshold before the member and
neck are chosen. The added `1` makes the final bound strictly positive.
The original operator and covector remain the arguments in every output.

`exists_common_onePhaseInverse_of_finite` only takes upper bounds for the
finite ranges of member constants and member thresholds. It permits an
empty carrier and retains the actual index type. It introduces no finite
sample, new datum, new positive weight, new frame, or new phase. It
uniformizes existence of inverses; it does not assert continuity of a
chosen inverse family or equality to an independently selected family.

## Consumer limits and original action

These modules do not establish
`continuation-maps--breaking-sliced-inverse` for the actual continuation
families. The uniform theorem has explicit hypotheses for the splice
defect, full-kernel bound and physical column. `TwoPatch.lean` and
`Splice.lean` provide a constructive reduction of those full-operator
hypotheses to component operators, exact source/target partitions and
forward/reverse cut estimates. Their native geometric instantiation is
still required. The actual finite breaking carrier is also an input here,
not constructed by `Finite.lean`.

In particular, the application must retain the common frame family
constructed by equation continuity and the physical phase constructed for
that same family. It must identify the component operators, prove their
kernel bounds at the original weight, and construct the forward/reverse
commutator estimates and physical column in the displayed original norms.
Regularity of the components alone supplies none of those uniform neck
estimates. No blueprint promotion follows from this report.

The generic operator argument already permits the literal instantiation
`D = fderiv ℝ sectionMap 0`. A wrapper that merely makes this substitution
would prove no additional native attachment. The missing work is the
coefficient/operator identification and the actual geometric estimates,
not notation for the derivative.

The manuscript invokes continuation breaking and gluing in
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, in the discussion
of monotone continuation and the chain-map/homotopy argument. The reviewed
results supply part of that analysis. No manuscript correction is
indicated by these two modules.
