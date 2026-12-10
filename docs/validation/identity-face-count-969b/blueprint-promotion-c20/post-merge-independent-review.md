# Independent corroboration of the merged identity-face count

Date: 2026-12-10. Action: `continuation-homotopies--identity-face-count`.
Claim: [#260](https://github.com/gexahedron/unit-vector-flows-lean/issues/260).

## Accepted implementation

PR #262 merged the implementation compiled at
`d986ec3fb394e3b036dbe4626cebcf8cc6808ec0`, with acceptance records under
`merge-validation-20261210/`. The provider execution is
[48574458136, attempt 1, round 3](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48574458136),
job `149260170163`, initial helper
`3a349974579f4bb15234e6374d628cfca2e01737`. This is the implementation
preserved by the present metadata update.

The root's parallel snapshot `0bf513b006e00c72e026164f905b8a97ab5434de`
also passed all twelve incremental implementation roots and the complete
fresh twelve-root-plus-Audit check in
[48577019079, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48577019079),
job `149260170979`, helper
`a087b9c8e18444f3413a2e812a2eed641465d868`. Its provider proof artifact
`16421741128` has SHA256
`a621c5d48699eb79d3675a255470f86723bdda3c8dc62b804a5831eadc49f3c1`.
That separately accepted snapshot corroborates the construction; it does
not replace the source binding of the merged implementation.

## Independent source and contract review

Only three implementation files differ between the two accepted snapshots:
`ExactConjugacy`, `RetainedComparison`, and `NativeCount`. The frontier and
paper reviewers inspected the differing source and actual compiled contracts.
The root additionally compared the entire current `RetainedComparison`
blob `bd812d7745280aef2e7ee9122aaca8419ef55c24` against its accepted
`fe58123242aba951032f325aff46fffa54bf6562` counterpart. Expanding exactly
three parenthesized local-notation projections to the same
`zeroNeckOrdinaryStrip` application makes the entire files identical after
whitespace normalization.

The actual final theorem types retain the existing
`select_retainedStageSection`, its original selection windows and rate
witnesses, the full native fibre and complete chord carriers, the literal
fixed-state derivative index at the original weight, and the original
installed relative continuation character. Distinct complete chords have
an empty index-zero fibre; an equal pair has exactly the stationary strip
with coefficient one. Every relative parameter and every original proper
stage, including the empty stage, is covered. No supplied packet family,
index-comparison conclusion, or coefficient conclusion is an added premise
of the final original-selector exports. The five critical public-type
fingerprints and all six definition-body fingerprints agree across the
two accepted implementations. No manuscript amendment is required for
this action.

## Current-source Audit and provider checks

The complete merged raw Audit is 496,347 bytes, SHA256
`69a89ccb287bf8d8cd40b6ca9bd6bd85ab92c0c43d020b03f9dc3340c7ea914b`.
Independent reviewers rehashed it and reconciled every raw record against
the published parsed inventory and exact Audit implementation. It contains
473 originating declarations, 331 private and 142 exported, across twelve
implementation origins, with all 70 required public heads and six complete
definition bodies. All recursive axioms belong to `propext`,
`Classical.choice`, and `Quot.sound`. Generated declarations outside the
contribution namespace are included by actual module origin.

The build reviewer independently authenticated the live run, job transcript,
six provider artifact records, executed helper/policy files, successful
control, merged owned-source blobs and configuration pins. The successful
round artifact is `16421193508`, 10,941,261 bytes, SHA256
`56e8d9f77ebe953970b700a667cf0b9bd1848168f78e67df7415fdc29129cf84`.
The published mechanical referee supplies the complete ZIP replay,
thirteen fresh roots, thirteen strict logs, 78 output facets, and full
integration-input traversal. The post-merge read-only review inspected
that published replay and did not repeat the large ZIP/native replay
during the executor outage.

The earlier root snapshot has the same 473-total inventory but a different
333-private/140-exported split. The active evidence uses the merged
implementation's 331/142 split.

## Fresh-main preservation

At main `f983ea012673ad8cb7857c61e0e7ad12d7efe39e`, all thirteen owned
source blobs equal the accepted merged source. A hierarchical Git-tree
comparison found every pre-existing project source and common Lean build
configuration unchanged from the accepted merge; eight unrelated modules
are additions outside this proof. PR #256's proposed section-record
strengthening had not landed at this baseline.

The metadata migration retains the original action statement and assumptions,
uses its six actual Proved inputs, and preserves every other active action
and all peer removals. Its separate current-tree migration and normal-builder
receipts establish the concrete blueprint update. This completes the one
identity-face-count action; it does not assert that the entire Jain proof is
unconditional.
