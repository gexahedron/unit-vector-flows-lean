# Ordinary splice recovery and finite coefficient audit candidate

**UNCOMPILED source-only design. The audit has not run. No mathematical or
compiler acceptance is claimed.**

This package prepares one exhaustive audit and an explicit prospective
contribution manifest for six already frozen implementation modules. It does
not edit or copy those proof files, activate a production manifest, modify a
workflow, or dispatch a build.

## Source scope

The four recovery modules are frozen at
[`d19f9d00f978e7f74ca47143b1fd4436cc43c908`](https://github.com/gexahedron/unit-vector-flows-lean/commit/d19f9d00f978e7f74ca47143b1fd4436cc43c908).
The two finite-coefficient modules are frozen at
[`a4c6e3b974dd258e062e01eac64da5d90d41b3e2`](https://github.com/gexahedron/unit-vector-flows-lean/commit/a4c6e3b974dd258e062e01eac64da5d90d41b3e2).
Their exact source paths, complete hashes, direct imports and required
declarations are recorded in [AUDIT-INVENTORY.json](AUDIT-INVENTORY.json).

| Owned logical module suffix | Public theorems | Public definitions | Explicit private theorem contracts |
| --- | ---: | ---: | ---: |
| `Analysis.RegionalFiberDifferenceFirstJet` | 1 | 0 | 0 |
| `Unconditional.ContinuationPreglueResidual.AmbientFirstJet` | 4 | 1 | 0 |
| `Unconditional.ContinuationPreglueResidual.AmbientOrdinaryDifference` | 3 | 2 | 1 |
| `Pairwise.NativeContinuationPreglueOrdinarySpliceRecovery` | 3 | 1 | 1 |
| `Analysis.SpatialCoefficientFirstJetFiberBound` | 1 | 0 | 0 |
| `Pairwise.NativeContinuationPreglueOrdinarySpliceCoefficients` | 4 | 1 | 0 |
| **Total** | **16** | **5** | **2** |

The six sources use production dependencies and each other. The displayed
source-command counts do not predict Lean's generated or private constant
counts. Those actual totals and recursive axiom sets remain unknown.

The [four-module source review](https://github.com/gexahedron/unit-vector-flows-lean/blob/16ef28bab0d69036ad896566008126e4111bc4ef/docs/research/continuation-readout-retention-6e96/splice-recovery-candidate/independent-source-review.md)
and [two-module source review](https://github.com/gexahedron/unit-vector-flows-lean/blob/52f0f87216e499ba6beb8d8805bf07c11ba8542d/docs/research/continuation-readout-retention-6e96/splice-coefficient-candidate/independent-source-review.md)
found no concrete source-mathematics or inspected-API blocker. Both are
explicitly uncompiled reviews.

## Audit contracts

The prospective root is
[`NativeContinuationPreglueOrdinarySpliceAudit.lean`](JainFirst/Pairwise/NativeContinuationPreglueOrdinarySpliceAudit.lean),
SHA-256 `5e92bea3b5f2ea2ae6be40508074ecdfc3d0ad6a260ed335e75d5974ae7d17aa`.
It directly imports every owned module both publicly and with `import all`.
Its explicit inventory requires **21 complete public types**, **five actual
definition bodies**, and **two complete private theorem types**.

The five printed definitions are `ambientChordError`,
`negativeOrdinaryAmbientDifference`, `positiveOrdinaryAmbientDifference`,
`ordinaryRecoveryCoordinates`, and `ordinaryFiniteFirstJet`. These bodies
expose the actual physical errors, the retained coordinate reader, and all
terms of the finite first-jet expression.

The private helper `firstJet_sub_le` is resolved only inside the actual owner
`AmbientOrdinaryDifference`. The private helper
`ambient_translatedDifference_contDiffAt` is resolved only inside
`NativeContinuationPreglueOrdinarySpliceRecovery`. Each resolution must be
unique, private, and of theorem kind. No helper is required in unrelated
owners.

## Exhaustive origin and safety checks

Ownership comes from Lean's actual module-origin table
(`getModuleIdxFor?` and `header.moduleNames`), not a namespace test. A single
pass groups every imported constant by those six origins; the audit then
visits every grouped constant, including local instances, private auxiliaries,
and generated declarations.

For each visited constant the audit rejects a newly originating axiom, an
unsafe declaration or a partial declaration. It checks the type and every
available stored body for free variables, metavariables and loose bound
variables. Definitions, theorems and opaque declarations must expose their
stored body under the direct `import all`; the audit also checks every
recursor reduction rule's right-hand side. Recursive axiom collection allows
only `propext`, `Classical.choice` and `Quot.sound`.

All required types and definition bodies are rendered with deep-term and
proof printing enabled and a high explicit pretty-printer step limit.
Any ordinary or Unicode ellipsis rejects the audit. The printed records are
reconciled with the exhaustive scan through actual names, origins, kinds,
type/body fingerprints and explicit contract flags. Per-origin and total
records report observed counts, checked stored bodies and recursor rules,
and actual axiom unions.

The record prefix is `ORDINARY_SPLICE`, with `PUBLIC`, `PRIVATE`,
`CONTRACT`, `AXIOMS`, `ORIGIN`, and `TOTAL` records. There are no explicit
structure contracts in these six source files. The structure-contract and
private-definition printing branches from the general template are removed
to keep this candidate scoped; their summary fields remain zero. Every
actual-origin constant is still visited, including any generated structural
or private-definition constant.

The preserved mechanism is the reviewed ten-owner design
`3764d98b`, through the two-owner specialization `76ca01da`. This statement
describes source provenance, not execution or kernel acceptance of those
research audits. The full origin scan, stored-body checks, recursor checks,
full-expression renderer and recursive axiom restriction are retained.

## Prospective build scope and mathematical limits

The manifest at
[`ci/lean/contributions/continuation-ordinary-splice-20261210-6e96.json`](ci/lean/contributions/continuation-ordinary-splice-20261210-6e96.json)
lists the exact six implementation roots and this audit, for **seven**
prospective fresh roots. It is stored inside this research directory, outside
the active contribution directory. A later reviewed compiler candidate must
materialize the exact frozen implementations at their logical module paths
and retain the pinned production controls. This package performs no cache
admission, dependency build, fresh replay or audit execution.

The mathematical scope remains the existing source statements: actual
ordinary ambient first-jet decay, recovery into the original ordinary tube,
and finite coefficient drift at the recovered coordinate. The original
section, original tube radius, original weight, and neck-quantifier order
remain bound by those statements. The explicit finite-dimensional settings
of the source are retained. This package does not turn finite coefficient
drift into preglue-gauge covariance, remove the geometric displacement
hypotheses, or prove a completed trace/cut-map estimate or sliced inverse.
