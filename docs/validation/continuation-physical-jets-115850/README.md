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
- Parent and last confirmed published checkpoint:
  `6cde6151a74faa7cf696e387e21850319744211a`.
- Branch: `codex/continuation-physical-jets-20261209-115850`.
- Existing draft: [PR #154](https://github.com/gexahedron/unit-vector-flows-lean/pull/154).
- Original claim: [issue #152](https://github.com/gexahedron/unit-vector-flows-lean/issues/152).

The newer source commit and this evidence checkpoint have not been confirmed
on GitHub. Connector calls returned `aborted before dispatch`; no remote
publication or merge is claimed. Existing user authorization covers a later
commit, push, merge, or evidence publication once access works.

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
published parent. Its manifest hashes the package's contents. Compiled
output binaries remain at their recorded local run paths and are not
duplicated in this compact source-and-transcript package.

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
