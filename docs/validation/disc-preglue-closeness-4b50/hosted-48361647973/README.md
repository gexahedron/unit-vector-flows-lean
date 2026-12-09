# Accepted hosted evidence: disc preglue closeness

This directory preserves the exact GitHub artifact and service metadata for
the original action `collar-coverage--disc-slice-preglue-closeness`.
The separate [contract acceptance](../contract-acceptance.json) records the
completed independent mathematical and evidence review. Its scope is this
action with the original supplied-reading and paper-family hypotheses; it
does not establish the complete Jain conjecture.

## Checked identity and results

| Item | Exact value |
| --- | --- |
| Repository | `gexahedron/unit-vector-flows-lean` |
| [Successful run](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48361647973) | `48361647973`, attempt `1` |
| Job | `148509511821` |
| Proof head | `b17191a65c516f34c11684f1329f93f4f46d1468` |
| Checked integration | `06100d8911f3b65b1de1cb51e262a25080c892d8` |
| Integration tree | `d5f071209d7d42938e5792afe1040f1d7c13b22e` |
| Actual base parent | `f8779befa0c7cc301fd3b7066b2db58af613dbd9` |
| Artifact | `16312497382`, exactly `6857163` bytes |

All **37 fresh roots** passed: **36 implementation modules and `Audit4b50`**,
with no compiler warnings or errors. The fresh audit covers **111 declarations**,
including **53 private declarations**, **51 required public types**, and
**six original definition records**. Its axioms are limited to `propext`,
`Classical.choice`, and `Quot.sound`.

[verification.json](verification.json) records the independent verifier's
`complete-hosted-scoped-evidence` result. Its SHA256 is
`c92ea8c2f7b8e0c93c1f081fe90ed6f247104ccacb99c33081aff0c77ef8fd82`.
Compiler verification and the separate mathematical acceptance are distinct
records; [the original-contract review](../original-contract-review.md)
explains the statement and its retained hypotheses.

## Reconstruct the exact artifact

From the repository root, choose a fresh output path and run:

```bash
python3 docs/validation/disc-preglue-closeness-4b50/hosted-48361647973/reconstruct.py \
  --output /tmp/disc-preglue-48361647973.zip
```

The helper checks all 14 committed parts against [archive-index.json](archive-index.json),
then checks the complete byte count and SHA256 before creating the output:

```text
017d7944f0d4567525588664f32a3e8030c870063f75bc2ee2b2c84954b2704a
```

The ZIP contains `evidence.tar.gz`, `evidence.sha256`, and `manifest.json`.
After extracting the ZIP into a fresh directory, check `evidence.sha256`
from that directory before extracting the inner archive. The inner archive's
SHA256 is:

```text
3a000776c01ac50b9e7465ced34316a6e74883b6db16e2ec36927220684bf4e9
```

The inner packet preserves all **314 manifest-bound files**, including the
complete fresh output bundles, receipts, normal and strict compiler logs,
source/control snapshots, and the actual cache-restoration receipt. The
service API snapshots, authentication record, manifest, and cache provenance
are also copied byte-identically beside the committed archive parts.

## Dependency and provenance boundary

Borrowed dependency binaries are **omitted**. The authenticated standard Lake
build and unchanged common fresh checker validated their use; the stable
inherited inventory records **32,422 files**. Those omitted binaries were not
locally rehashed during independent packet review. Fresh owned outputs and
their full evidence are included.

[The raw cache receipt](disc-preglue-4b50-incremental-cache.json) records the
actual restored key ending in `a9b5ba67c5075309fcc11db56d219cbcd2d1bae7-1`.
Its raw `cache_hit` string is `"false"` because this was a prefix match.
[Cache provenance](cache-provenance-complete.json) explicitly retains the
earlier unavailable restore-key observation; no complete historical cache-key
reconstruction or future cache save is asserted by that receipt.
