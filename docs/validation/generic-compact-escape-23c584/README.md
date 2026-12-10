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

## Accepted scoped validation

The exact proof head `81d9697f6d02c234f5907fb48046206e0801633a` passed fresh compilation and exhaustive audit in [run 48523338154, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48523338154). [PR #252](https://github.com/gexahedron/unit-vector-flows-lean/pull/252) merged it at `0563dde9cfd8e6c049a3719abf193c4257084384`.

The independent [read-only verifier run 48526240085](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48526240085) checked the original provider ZIP and checkpoint hashes, all 77,525 checkpoint inventory files, source/compiler/configuration bindings, strict commands, and all twelve fresh output companion hashes. Its small artifact was independently downloaded, matched to the provider hash, and the twelve owned outputs were rehashed. The complete actual-origin audit has one exported theorem, its full original type, and only the permitted standard three recursive axioms.

The [independent acceptance](accepted/independent-review.json), [complete verification report](accepted/verification.json), [original strict results](accepted/strict-results.json), and [readable-evidence inventory](accepted/readable-evidence-files.json) are committed here. The original controller receipt retains its honest `acceptance: none` field; independent mathematical and executable-evidence review supplies acceptance separately.

This is scoped fresh acceptance. Imported prerequisites keep their recorded verification boundary; no fresh whole-project build or recompilation of the compiler distribution is asserted. Native applications still need their own exclusion of subsequential limits.

## Coordination and active blueprint

The original action is already Formalized on current main through the canonical `JainFirst.Analysis.CompactEscape` package (accepted source `8e342f9580bfc4bb190da0c334ca77a512af7f0f`). This documentation preserves the independently accepted evidence for the implementation merged in PR #252 and adds no action credit or graph change.

The overlapping compact-path work was consolidated into [PR #257](https://github.com/gexahedron/unit-vector-flows-lean/pull/257), whose three implementation modules received an independent original-contract review from this session. Our alternate arc source remains preserved for reference and is not an additional completion.
