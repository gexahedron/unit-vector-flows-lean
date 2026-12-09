# Compact autonomous weights: source and contract review

## Decision and exact source

The minimal eight-head implementation matches the proposed compact autonomous-weight contract at the source level. Its proof strategy uses the existing equality of literal labelled polygon classes and the original coefficient evaluations. No new equality between independently chosen evaluations, endpoint reselection, regularity assumption, or square-zero hypothesis is introduced.

This is a mathematical source review, separate from compiler acceptance. The interrupted local attempt did not reach the implementation or its audit. The audit requirements below describe the source of the audit; they are not a claim that the audit executed successfully.

| Reviewed artifact | SHA256 |
| --- | --- |
| `JainFirst/Pairwise/CompactAutonomousWeightIdentity.lean` | `8977920b55602c2d97de16f4b59f68dca6ea20da6b842e2905989423a402faf9` |
| `JainFirst/Pairwise/CompactAutonomousWeightIdentityAudit.lean` | `f8f444c175c28bd825060a54286c6b685818a78ae200566500aeefd9e7265c34` |

Both files at [publication commit c99fab0c7ac2a21653b6554b9134e0090fd8e96f](https://github.com/gexahedron/unit-vector-flows-lean/commit/c99fab0c7ac2a21653b6554b9134e0090fd8e96f) were compared byte for byte with these reviewed sources and match. The contribution's sole action is `transverse-test-image--compact-autonomous-weights`. This action is a proposed adapter obligation; this review does not promote a record of unchanged main.

## Required public declarations

All heads below belong to `JainFirst.Pairwise.CompactAutonomousWeights`.

| Head | Kind | Contract check |
| --- | --- | --- |
| `evaluated_toContinuation` | Theorem | The same supplied integral evaluation and character are used on both sides of `Strip.toContinuation_polygonClass`. No comparison between independent choices is assumed. |
| `ordinary_toContinuation` | Theorem | Exposes the existing `stageContinuationWeight_toContinuation` for arbitrary original stage data, retaining both complete chords and the original edge units. The protected base and final stage are included. |
| `nativeEndContinuationExponent` | Definition | Uses the original `nativeTraceEndPairClassMap` and global `nativeTraceEndPolygonDegrees`, with the original negative sign, on the actual continuation class. |
| `nativeEndContinuationWeight` | Definition | Applies the original edge units to that exact exponent. |
| `nativeEndContinuationExponent_toContinuation` | Theorem | Rewrites the literal autonomous continuation class; no label or support is changed. |
| `nativeEndContinuationWeight_toContinuation` | Theorem | Identifies the resulting weight with the same original negative native-end evaluation. |
| `nativeEndContinuationWeight_quotient` | Theorem | Matches `stripWeight f (-nativeTraceEndModuliEvaluation ... q)` on the actual represented translation orbit. The nonstationarity premise is precisely the one needed to form that original quotient representative. |
| `nativeEndContinuationWeight_stationary` | Theorem | Uses the actual stationary strip's zero polygon class to obtain weight one. It does not assume that its Hamiltonian chord is constant in time. |

The native index is an arbitrary `Finset E × Bool`. Consequently the outgoing `true` end uses its actual Hamiltonian-image upper support and its original coefficient system. It is not replaced with the ordinary stage brane or the positive ordinary-stage exponent.

## Scope and prerequisites

The new native continuation weight is a literal natural evaluation. Future compact counts must use it or prove agreement with it. These theorems do not identify an unrelated continuation-weight definition merely by its informal meaning.

Weight one for a stationary strip does not prove its index, regularity, uniqueness, or multiplicity in an identity count. Likewise, an autonomous coefficient identity does not construct an outgoing change of boundary support, transport a weighted operator, prove compactness or gluing, or count a parameterized homotopy. Those obligations remain outside this contribution.

The three optional block-gauge wrappers are outside the Lean source tree and explicitly unchecked. The required eight-head inventory excludes them. The existing block coefficient comparisons may be rewritten using this core equality, but this review grants no fresh acceptance to additional wrapper statements.

## Audit design

The audit directly imports its implementation with both `public import` and `import all`. It checks the eight required public names for uniqueness, visibility, nonprivate status, origin module, and theorem-versus-definition kind.

Its exhaustive scan is independent of the required-name list: it collects every declaration originating in the implementation module, including generated and private declarations. It recursively checks their axioms against exactly `propext`, `Classical.choice`, and `Quot.sound`. Thus additional implementation declarations are not exempted by omission from the public inventory.

This source inspection found no unproved desired conclusion hidden as a hypothesis. Fresh successful implementation and audit receipts, followed by review of those receipts, remain necessary before compiler acceptance is claimed.
