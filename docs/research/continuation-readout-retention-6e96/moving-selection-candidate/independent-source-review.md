# Independent source review: selected moving readout retention

**SOURCE/API/MATHEMATICS REVIEW: PASS. UNCOMPILED; NO KERNEL ACCEPTANCE.**

## Exact source reviewed

The reviewed implementation is `NativeSelectedContinuationRegularityReadoutMovingSelected.lean`
at commit `2aad3c31da43faa8beee1b35194766866309355c`, Git blob
`2502c39d7291afb9b6d6ab6501adba12b9419cac`.
Its SHA-256 is `00b1b84a11511d7bcd33facdba4fc2b8ec230a1be9e78855315e6494928e95ea` (391 lines).

The original production wrapper was independently read at main revision
`26c3ec3effb25e564baaa902f09cf9de01ff4a90`; its SHA-256 is
`ba661dcb6f63a298ad33a1ee433303ad59ec448e7591df366adf4ecc6928dc5f`, identical to the author's frozen production input.
The frozen stronger moving-constructor and property-preserving Sard candidates
remain the previously reviewed sources at `feb57f942cde3a9e2825a4074706e3d4eaa96a40`.

## Complete declaration and proof comparison

All five corresponding theorem blocks, including their entire proof bodies,
and the entire family-predicate definition reduce to the original production
blocks after removing only these intended changes:

- The declaration-name suffixes.
- The additional `Nonempty (ChartReadoutGeometry incl C)` conjunct under the existing chart existential.
- Replacement of `NativeRegularAt` by `NativeRegularAtWithChart` with that exact property.
- Replacement of the chart producer and residual theorem by their property-retaining counterparts.

The comparison is exact modulo whitespace. Thus it preserves all explicit
inputs and their order, all spectral/end-jet deductions, all endpoint and
brane casts, and the original proof of both residual conjunctions.

This is a source comparison, not evidence that Lean elaborated either candidate.

## Actual witnesses and geometry

The generic proof forms exactly the original embeddings, compact support,
moving endpoint branes and complete chord paths. Its support transports alter
only membership proofs. Both profile endpoint cases use the original private
spectral transport helpers imported from their owning modules.

The final constructor call returns geometry on the same C whose centre
parameter and centre map identify the given original c and u. The stronger
moving constructor retains the final physical readout radius after the moving
gauge, not an earlier raw-coordinate radius. The family, original weight and
boundary tracks in the dependent geometry type are the original ones.

The selected packet proof uses the original retained datum
`retainedData hQ W p s b`, the same K, and exactly the same outgoing/incoming
packet fields. The full end-jet proof still quantifies over every auxiliary
parameter d and every original native solution v with the displayed endpoints.

For fixed endpoints, the property-preserving Sard proof keeps the certificate
inside the same existential C as the actual off-centre x. It retains the
original state-domain, smooth-core, physical-map, section-zero, Fredholm,
index and derivative-surjectivity facts. No independent chart is paired with
an old weak regularity witness.

The full input/output chord carriers remain those of the retained datum.
Their production finiteness theorems supply the two countable residual
conjunctions. There is no added finiteness premise, energy cutoff or index
restriction.

## Forgetful compatibility and one upstream parameter

The new forgetful theorem introduces the same input, output and u and applies
`NativeRegularAtWithChart.toNativeRegularAt`. The latter discards only the
extra property and returns the same C and x. Both sides of the family-level
theorem have exactly the same auxiliary parameter c.

The adapter makes no choice of c, no choice of a new selected cylindrical
member, and no replacement of K. Its residual predicate can be one of the
nine branches of a stronger predicate on the original PaperContinuation type,
before the single original common-parameter argument is applied.

An arbitrary previously fixed weaker chart, or a parameter previously chosen
only by the weaker existence theorem, is not retroactively certified. That
boundary is explicit in both the source and the author documentation.

## API and scope

The unchanged production imports supply the named moving branes, their
physical support identities, private endpoint-cast helpers and full carrier
finiteness theorems. The additional local finite-dimensional feature-space
instance follows the same finite-product proof as the frozen moving
constructor; it is a derived local instance, not a new theorem assumption.

The six existing strengthened declaration blocks and the seventh forgetful
theorem reveal no source-level mathematical or API mismatch. Compiler checks
remain necessary for the dependent brane transports, private-helper access,
finite-dimensional instance synthesis and property-preserving Sard calls.

No source equation for the splice defect, two-sided parametrix, uniform
sliced inverse, whole-action closure or blueprint change follows from this
review. All code remains outside the production module tree and contribution
manifests.
