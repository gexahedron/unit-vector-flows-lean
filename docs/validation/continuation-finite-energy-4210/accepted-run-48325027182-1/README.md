# Complete accepted compiler evidence: continuation finite energy

This directory preserves the complete original successful artifact and all inputs
and receipts used by the independent local verifier. The original common Lean
checker freshly elaborated all seven contribution roots, including the exhaustive
audit. The frozen independent verifier then rehashed every original scoped member,
all 42 fresh output facets and all seven owned compiler logs.

The audit covers 24 required public declarations, including 21 theorems and three
complete contract definitions, across six implementation origins. Its exhaustive
actual-origin scan contains 129 declarations: 64 private and 65 exported. Recursive
axioms are restricted to `propext`, `Classical.choice`, and `Quot.sound`.
The original paper contract and complete printed types/bodies were separately
accepted in the [paper review](https://github.com/gexahedron/unit-vector-flows-lean/blob/954fffd96b8a6a4ee485a1d8b313c31fd5be0bac/docs/validation/continuation-finite-energy-4210/final-raw-evidence-review-paper-51e49d24.md)
and [second review commit](https://github.com/gexahedron/unit-vector-flows-lean/commit/7510b3f25146a56c0d6f5b315df44bd9255cb29a).
These reviews accept the original action conditionally on its retained construction
and analytic data. The compiler receipt itself keeps its original wording that a
separate mathematical review is required.

## Exact identities

| Item | Identity |
| --- | --- |
| Successful producer | [Run 48325027182, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48325027182), job 148377659765 |
| Original provider artifact | 16297263218; 3,900,692 bytes |
| Final reviewed proof head | `51e49d24ecccd52574698a52f4e85145214fe64a` |
| Actually compiled PR merge and workflow commit | `dbdeb666c1a4cbc3966ad3f00c1b34323887a8e2` |
| Actual compiled tree | `1d96179ac1300193406fb53ee278ad0323d2fa9d` |
| Actual integration base | `cb37c63a01284fb9bf0df76d21f2e44d7a368bf6` |
| Original proof-reference ancestor | `a85dae74dca74188be2acc09288f8dc205b528cc` |
| Exact frozen local verifier SHA256 | `f4676a9f94a130f27e01475ce3cd4bf315f008f14737ad35f5f8aa3781258561` |
| Expected current-source spec SHA256 | `8f971e7ce5f2723bddcb5d3e84efa120c78819b8636855335cd22ac2c288f760` |

The packet's `proof_source_reference` field names the original ancestor. The
compiled sources include the reviewed corrections at the final 51e49d24 head;
all seven current source hashes are pinned explicitly in the expected spec.
The original packet manifest SHA256 is
`f7935481bb8920760d05456153991cd11966e26f61f5c754bcb7a832ddfc877c`.
The contribution source manifest has the distinct SHA256
`5f520740abfa34d5bf018cbb479f6e762872e875c2c4eca5c625ae8780e55f02`.

## What is preserved

The deterministic complete bundle contains 128 regular files with 58,591,216 total
file bytes. It retains the full original ZIP; the exact verifier/spec/source-tree
deriver; all provider records and independent source snapshots; every original
owned output and log; the complete 17MB borrowed-input inventory; and every
independent verification receipt, including optional raw-input coverage.
The complete actual tree inventory includes 17,641 entries and 758 individually
rehashed Git tree objects. Exact authenticated API root text and derivation
provenance are retained with it.

The 13,269,239-byte compressed bundle is stored as 26 base64 parts. The index
records every encoded/decoded part's size and SHA256 plus the reconstructed
archive and manifest hashes. Its reconstructed archive SHA256 is
`510d92d3426c49ce69260533b12fc08c36470362a2f1c422f3498c547784d44f`.
The original provider ZIP SHA256 is
`060c7cdd2c9929d06c142a7fb8c865fced401eec915492c5cbee85ca84d947b7`.

The complete bundle was reconstructed locally from these parts and every one
of its 128 files rehashed before publication. Each uploaded part's returned Git
blob ID was also checked against the locally computed content-addressed ID.
The full borrowed-input inventories preserve the original trusted standard Lake
cache provenance; no inherited raw-body completeness condition was added.

## Read and reproduce the review

The readable `independent-review.json`, `packet-inventory.json`,
`parsed-audit.json` and complete `Audit.log` are available beside the encoded
bundle. `bundle-manifest.json` inventories every file in the complete archive.

From a checkout containing this directory, choose a new output directory:

```sh
python3 docs/validation/continuation-finite-energy-4210/accepted-run-48325027182-1/reconstruct.py \
  --output /tmp/continuation-finite-energy-complete-review
```

Reconstruction verifies both part encodings, the complete compressed archive,
its manifest, every extracted regular file, and the original provider ZIP.
It executes no archived code. To rerun the frozen data verifier afterward:

```sh
python3 /tmp/continuation-finite-energy-complete-review/contents/control/receiver.py \
  --spec /tmp/continuation-finite-energy-complete-review/contents/control/expected-spec.json \
  --provider /tmp/continuation-finite-energy-complete-review/contents/input/provider \
  --snapshot /tmp/continuation-finite-energy-complete-review/contents/input/snapshot \
  --zip /tmp/continuation-finite-energy-complete-review/contents/original/artifact.zip \
  --work /tmp/continuation-finite-energy-complete-review/new-verifier-work \
  --output /tmp/continuation-finite-energy-complete-review/new-verifier-report
```

That verifier makes no network request and invokes neither Lean nor a cache
restorer. It checks the preserved original execution evidence and records the
trust boundary of supplied authenticated provider records explicitly.
