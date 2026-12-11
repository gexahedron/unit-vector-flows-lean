# Checked continuation physical-jets analytic checkpoint

All eleven implementation modules and the exhaustive audit have passed the
repository's unchanged strict checker with Lean 4.36 and
`warningAsError=true`. The actual audit contains 91 declarations, including
67 private declarations and 21 required public theorem heads from eleven
implementation origins. Every recursive axiom belongs to `propext`,
`Classical.choice`, and `Quot.sound`.

The original action `continuation-maps--breaking-physical-jets` remains
**Open**. This checkpoint proves the analytic reduction from the original
correction size bounds to component value convergence and from convergent
graph values to every physical chart derivative. The same-map native
recovery packaging and the final application to all nine original paper
constructors remain to be implemented and reviewed.

## Source and publication identity

- Checked local source commit: `5f252a80e043151e65c44afa1cc88d4a0f67c203`.
- Parent of the checked local source checkpoint:
  `6cde6151a74faa7cf696e387e21850319744211a`.
- Verified GitHub source publication:
  [`0cdcd374509ecce11ac6f698d67927530163d49b`](https://github.com/gexahedron/unit-vector-flows-lean/commit/0cdcd374509ecce11ac6f698d67927530163d49b).
- Branch: `codex/continuation-physical-jets-20261209-115850`.
- Existing draft: [PR #154](https://github.com/gexahedron/unit-vector-flows-lean/pull/154).
- Original claim: [issue #152](https://github.com/gexahedron/unit-vector-flows-lean/issues/152).

The newer source and all three review documents were published to the same
isolated branch and PR #154 after access resumed. An independent remote read
verified all twelve Lean blob identities, the contribution manifest and the
reviews. The source publication tree also exactly equals the corresponding
local Git tree. No peer source or blueprint path changed.

This evidence checkpoint adds both complete archives and the attempt-history
inventories. Its exact durable commit is recorded in PR #154 and issue #152.
See [publication.json](publication.json) for the source and artifact bindings.
The older `remote_publication_confirmed: false` field in the original
committed-source binding and archived reviews is retained as historical
capture metadata. The PR remains draft and the original action remains Open.

The explicit [committed-source binding](committed-source-binding.json)
checks that all twelve committed Lean files, including the audit, equal
the exact bytes used in the accepted local compiler receipts. The receipts
retain their original source-commit metadata from execution before the local
source commit; their recorded source hashes and the binding establish which
newer source was actually checked.

## Evidence package

[checked-evidence.tar.gz](checked-evidence.tar.gz) is 5,933,269 bytes and has
SHA256:

```
ee8d8bf4e7624bd4ccc6a237bb4533afd4096236372d1f0d78a7547345a038aa
```

It contains the complete compressed actual audit transcript with full
serialized theorem types, all twelve checked source snapshots, per-module
strict receipts and compiler logs, source and imported-artifact qualification
maps, checker and driver snapshots, independent review documents, the
expanded contribution manifest, and an exact source patch relative to the
published parent. Its manifest hashes the package's contents. Actual compiled
output bytes are preserved in the separate attempt-history archive below.

## Complete attempt history, including failures

[all-attempts-compiler-evidence.tar.xz](all-attempts-compiler-evidence.tar.xz)
is 10,475,056 bytes and has SHA256:

```
a18af707669b041313ed38acd6dfef620c397dc2c5285a3d2b9069a3999faa19
```

It preserves all 466 original ordinary build-run files across 17 recorded
run directories, including failed, interrupted and empty attempts. Its 482
files include 336 actual compiled output facets, complete original logs,
receipts, plans, qualification maps, runner scripts, task history and four
exact-hash recovered early drivers. Borrowed dependency symlinks are excluded;
their original qualification records remain available. Every archived file
was checked against its SHA256 after decompression.

The [run index](all-attempts-run-index.json),
[file inventory](all-attempts-file-inventory.json),
[archive binding](all-attempts-archive-binding.json) and
[control notes](all-attempts-control-notes.md) retain the original pass, fail,
blocked and incomplete statuses. Some overwritten intermediate failing-source
versions and raw controller console text were never saved as files. The notes
disclose those gaps and clearly label reconstructed control summaries.

There is **no currently failing root** among the eleven implementation
modules and Audit. The last historical owned-root failure was `C0Smooth` in
run `1796828449440074871`; the corrected current source passed in
`1796828509073826074`. `C0GradientOpen` also passed after its earlier failure.
The remaining original-family adapter is unimplemented, so it has no claimed
compiler pass or failure. Complete-action acceptance remains pending.

## Accepted local compiler results

The final generic all-jet theorem passed in local run
`/home/agent/jain-115850/build/1796828509073826074`. The exhaustive audit
passed in local run
`/home/agent/jain-115850/build/1796828551869842861`. Successful prerequisites
from earlier runs were reused only after matching their sources, imported
companions, compiler, outputs, and logs. A reused successful module does not
turn a failed enclosing run into a successful full build.

See [analytic-core-review.md](analytic-core-review.md) and its
[machine-readable companion](analytic-core-review.json) for the independent
source and evidence review. The [original-contract review](original-contract-review.md)
records the unchanged central component, negative shift by `-R`, positive
shift by `+R`, all-nine-family scope, and remaining attachment obligations.

## Resume

Use the existing local checkout at `/home/agent/jain-115850/repo`, or extract
the archive into an empty directory and apply
`continuation-physical-jets-115850-checked-source.patch` on its exact published
parent. The source patch's SHA256 is
`d49917ed0c28eb5fe6b8bfdec8e2022cbcc97053619bbbf547f7d5f059ed4724`.

The contribution manifest is
`ci/lean/contributions/continuation-physical-jets-115850.json`. It now lists
all eleven implementation roots and the exhaustive audit root. Follow
`docs/build-cache.md` to reuse qualified compiled caches and run fresh checks
for any subsequent source changes.

The remaining mathematical application must use the exact supplied retained
frames, state function, original weight, equation, and finite-energy results.
It must derive the generic graph theorem's value-convergence premise from
the checked correction-decay consumers. It must cover both breaking signs,
both moving directions, the whole sequence, and every derivative within the
full closed strip. No extra gradient, compact-confinement, or jet-convergence
hypothesis should be added to that final paper-family contract.
