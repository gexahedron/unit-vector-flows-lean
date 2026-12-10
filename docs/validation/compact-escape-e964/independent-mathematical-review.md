# Independent mathematical review: compact escape

Reviewer: session e964, `claim_audit` subagent. Date: 2026-12-10.
The reviewer did not author either the implementation or its audit.
Action: `generic-topology--escape-from-unique-limits`.

## Exact source

| Source | SHA256 |
| --- | --- |
| `JainFirst/Topology/CompactEscape.lean` | `6c4f24b9e89bf26a19a09722348160db26ff1b529d80592aa5eb028ab1e7cb40` |
| `JainFirst/Topology/CompactEscapeAudit.lean` | `592a9e119b30211fd0138551bcb850a0f7b64ec87495837ad40fccdbcd72960d` |

The implementation has Git blob `edd84c04951f438ba19d5a6d72f2ae0936faa920`.
The audit has Git blob `6814e2ef689073ddf507633f81b0e31ec6f237fb`.

## Original statement and public contracts

The original action states that, for a curve from the nonnegative real ray into
a first-countable space, exclusion of every convergent subsequence of every
cofinal parameter sequence implies eventual avoidance of each compact subset.
The convergence is in the given topology. The curve need not be continuous, and
the target need not be Hausdorff.

The three public theorem types have distinct purposes:

| Head in `JainFirst.Topology.CompactEscape` | Contract |
| --- | --- |
| `eventually_not_mem_of_no_subseq_limits` | Generalizes the argument to a nonempty directed preorder supplied with an explicit cofinal sequence. |
| `eventually_not_mem_of_no_subseq_limits_nnreal` | Instantiates that general theorem on the original nonnegative real ray using the actual sequence of natural numbers. |
| `eventually_outside_compacts_of_no_subseq_limits` | Gives the explicit threshold for every compact subset of the original target. |

The latter two heads have exactly the original parameter, topological, and
subsequence quantifiers. In particular, the strictly increasing map is a
subsequence of the same selected parameter sequence, and the conclusion uses
the same curve. The generic theorem's cofinal-sequence input is explicitly
discharged in the nonnegative-real specialization; it is not an extra assumption
on a native application.

## Proof verification

Assume failure of eventual avoidance of a compact set. For each term of a
cofinal lower-bound sequence, frequent membership selects a parameter above
that lower bound with image in the compact set. These selected parameters tend
to infinity: any fixed lower bound is eventually below the original cofinal
sequence and therefore below the selected parameters.

Mathlib's compact-subsequence theorem, with first countability of the given
target topology, extracts a strictly increasing subsequence whose images
converge in that topology. This is precisely an instance forbidden by the
original exclusion hypothesis. The proof does not assume continuity, an
embedding, a stronger topology, a preexisting proper map, or uniqueness of
limits. The compact set is arbitrary, so the final explicit threshold may
depend on that compact set, as the original statement requires.

## Audit design review

The scanner requires the actual implementation origin as both a direct public
import and an import-all. It verifies all three required heads exist publicly,
are theorem constants, and have exactly that originating module. It inventories
all declarations from that origin, including private and generated ones, and
recursively permits only `propext`, `Classical.choice`, and `Quot.sound`.
Complete public types are emitted without elision; open types are rejected.
Namespace matching alone is not used as evidence of ownership.

## Acceptance boundary

Independent mathematical source review: accepted for the complete original
compact-escape action. No paper correction or extra hypothesis is needed.
The source statement supplies the generic topological theorem only. Native
consumers still have to prove their own same-sequence exclusion hypothesis in
the actual interior topology, as required by the original action's assumptions.

Execution review is pending the final exhaustive-audit output and the standard
fresh owned-root receipts. This document does not yet claim their success.
