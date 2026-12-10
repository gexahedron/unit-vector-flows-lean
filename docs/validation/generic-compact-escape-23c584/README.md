# Compact escape from excluded subsequential limits

Action: `generic-topology--escape-from-unique-limits`; coordination: issue #250.

## Exact mathematical scope

For an arbitrary map `c : ℝ≥0 → X` into a first-countable topological space, assume that every sequence of times tending to infinity has no strictly increasing subsequence whose images converge to a point of the same space in its given topology. The theorem proves that `c` eventually leaves every compact subset of that space.

The proof negates escape from one compact set, selects `t n ≥ n` with `c (t n)` in that same set, proves that these selected times tend to infinity, and applies the pinned Mathlib theorem `IsCompact.tendsto_subseq`. The resulting original-map subsequence contradicts the supplied exclusion. Neither continuity nor Hausdorffness is assumed. The native application still has to establish the exclusion in its actual interior topology; this source does not replace that premise with a new topology or a replacement curve.

## Sources and required check

Implementation: `JainFirst/Unconditional/Gluing/CompactEscape.lean`.

Public theorem: `JainFirst.Unconditional.CompactEscape.eventually_not_mem_of_no_convergent_subsequence`.

Audit: `JainFirst/Unconditional/Gluing/CompactEscapeAudit.lean`. It checks actual module origin, exported theorem kind, every originating declaration including private/generated declarations, closed complete types, and recursive axioms restricted to `propext`, `Classical.choice`, and `Quot.sound`.

Contribution manifest: `ci/lean/contributions/generic-compact-escape-23c584.json`.

Pinned external source: Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Topology/Sequences.lean`, and the same pin's nonnegative-real/order APIs.

## Validation status

Source checkpoint only. The local workspace was offline during publication. No compiler result, successful audit output, independent final evidence acceptance, or blueprint status promotion is claimed. The two owned roots must pass fresh strict compilation and independent original-contract/evidence review before acceptance. No shared controller, dependency pin, paper, blueprint, peer source or other action is changed.
