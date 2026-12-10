# One common continuation parameter with the original readout witnesses

**UNCOMPILED SOURCE CANDIDATE. No compiler, axiom-audit or full-action acceptance is claimed.**

This file assembles the nine strengthened family predicates on the original
`PaperContinuation` type. The original problem data, selected cylindrical
members, positive weight and full endpoint carriers are unchanged.

The implementation is
[NativeSelectedContinuationRegularityReadoutPaper.lean](JainFirst/Pairwise/NativeSelectedContinuationRegularityReadoutPaper.lean).
Its source SHA-256 is `5b9e1953f1e7713ee5d854e46818bca7f49a6a92e69262bac7d5a4bc7172635a`.

## Original argument retained

Each family wrapper first constructs the actual chart together with its
readout geometry, then applies the property-preserving Sard theorem. The
result keeps the geometry certificate under the same existential C as the
actual state x, physical-map identity, section zero, Fredholm operator,
index and surjectivity proof. It does not add a second unrelated chart.

The strengthened paper predicate matches exactly the nine original cases:

1. Ordinary-stage continuations.
2. Compact physical pairs.
3. Compact final pairs.
4. Ordinary to incoming.
5. Incoming to ordinary.
6. Selected compact members.
7. Ordinary to selected incoming.
8. Selected incoming to ordinary.
9. Selected moving comparisons.

Every case uses the same original packet-derived spectral, full-end-jet and
endpoint-finiteness arguments. The new property introduces no extra analytic
hypothesis. The nonmoving and moving wrappers do not choose an auxiliary
parameter separately.

For any countable collection of original problems fixed in advance, the
existing `exists_commonRegularParameter_mem_open` theorem is applied once
to the stronger predicate. The resulting c lies in the same prescribed open
set. The ball version fixes the original curvature-control ball before that
same selection.

The forgetful theorem applies the corresponding family-level forgetful map
case by case. It gives the original `PaperFamilyRegular` at exactly the same
c and preserves each already exhibited C and x. It does not reselect an end
member, continuation family or chart.

This construction must be used upstream when choosing the common auxiliary
parameter. It cannot enrich an arbitrary weak chart or a parameter that has
already been fixed using only the original weaker selection theorem.

## Source comparison

The entire predicate, residual theorem, open-set selector and ball selector
reduce to their production declarations after reverting only the strengthened
predicate and theorem names. Both full theorem statements and proof bodies
were compared, modulo whitespace. The new forgetful theorem has nine explicit
cases and introduces no existence or choice step.

The original production source is
`JainFirst/Pairwise/NativeSelectedContinuationRegularityPaper.lean`
with SHA-256 `ea41dbd118f49144389421bf086fd2a7de0f87168e071e2b0fcfaaf15bfa15db`.
The original inductive problem type is imported and reused; it is not copied
or redefined. The source has one new definition and four new theorems.

## Scope

This assembly addresses retaining the required chart data through the one
common parameter selection. It does not assert that an older weak witness
already carries the certificate. It does not supply the nonzero preglue
residual correction, cutoff operator estimates, two-sided parametrix, or
uniform inverse for the full one-phase slice.

The source is outside the production module tree and contribution manifests.
The full action `continuation-maps--breaking-sliced-inverse` remains Open.
