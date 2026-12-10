# Compact escape from excluded subsequential limits

Claim: [#248](https://github.com/gexahedron/unit-vector-flows-lean/issues/248).
Original action: `generic-topology--escape-from-unique-limits`.
Original contract read at `61607d9d81dc6be81a988d753e797a2e6d5eaa59`.

## Original statement and exact implementation

Let X be first countable, with its given topology, and let c map the nonnegative real numbers to X. Assume that for every sequence of parameters tending to infinity, every strictly increasing subsequence, and every x in X, the corresponding c-values do not converge to x. Then c eventually avoids every compact subset of X.

The final public theorem is
`JainFirst.Topology.CompactEscape.eventually_outside_compacts_of_no_subseq_limits`.
Its parameter type `NNReal` is exactly the nonnegative-real half-line. It returns an explicit threshold for each compact subset. The preceding theorem gives the equivalent filter formulation, and the general first theorem isolates the use of a cofinal sequence in the parameter order.

## Proof

If c fails eventually to avoid a compact K, for each natural number n choose a parameter t(n) at least n with c(t(n)) in K. The sequence t tends to infinity by comparison with the natural numbers. The pinned mathlib theorem `IsCompact.tendsto_subseq` gives a strictly increasing subsequence converging to a point of K, contradicting the original exclusion assumption.

The proof does not assume c is continuous, that X is Hausdorff, that K is sequentially closed, or that a native quotient has any stronger topology. First countability supplies compact subsequence extraction. No project theorem is imported; this reduces the generic action directly to pinned mathlib.

## Scope of the native applications

A later native application must establish the exclusion hypothesis for the same parameter sequence and the actual interior topology, using the original readings and uniqueness statements. This theorem does not prove that geometric hypothesis, build a proper ray, construct a collar, or close the final graph theorem.

No manuscript amendment is indicated: the exact abstract compact-subsequence argument recorded for the action is now implemented without changing the original statement or assumptions.

## Validation boundary

The implementation has passed a direct warning-as-error diagnostic with the pinned Lean 4.36 compiler and read-only pinned mathlib artifacts. The contribution manifest requests fresh implementation and exhaustive audit checks in the unchanged standard Lean CI workflow. The audit enumerates all declarations by their actual implementation module, checks all three required exported theorem heads and complete types, and recursively permits only `propext`, `Classical.choice`, and `Quot.sound`.

Blueprint publication awaits the successful fresh standard build, exact artifact review, and independent original-contract review. Diagnostics and the manifest alone do not promote the action.
