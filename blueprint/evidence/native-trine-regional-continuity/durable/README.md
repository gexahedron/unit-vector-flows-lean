# Durable native-continuity compiler evidence

This packet records the previously accepted provider archive for immutable proof
`3ef4622c4de235583424cc1261a04d03568de9b0`, workflow helper `3e4754cbdc796cad54650523c4ddea15cf7d8990`, and
[run 47685872804](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47685872804).
The frozen full-archive verifier was `7ea5b087a9bf75eb10d8cb1c28a017079886ce41662d195fca84f1e4dbe4b02c`. Its authenticated result and
the separate independent final-artifact acceptance are retained in `review/`.
The packager does not grant new compiler acceptance or execute Lean.

## Retained original bytes

Every original ZIP entry except the 42 owned compiled output parts is preserved.
This includes all project receipts, logs and failed-attempt histories, source and
configuration snapshots, the exact import graph, source-replay policy/results,
external source/output inventories, bootstrap provenance, and original manifest.
The original metadata bytes are base64 encoded in streaming JSON Lines and gzip
compressed into ordered files of at most 1 MiB in `original-metadata.jsonl.gz.parts/`.
`original-metadata-parts.json` binds each part and their exact concatenation. `index.json`
binds every durable file, the original ZIP digest, manifest, and prior reviews.
No receipt or log is reserialized inside this original-byte archive.

The seven owned receipts/logs are also stored plainly under `owned/`. The actual
six-origin audit, including private and generated declarations, is copied to
`audit/`: 141 declarations and 24 required public
heads: 20 theorems and four definitions. The original audit log remains in the retained byte archive.
`compiled-output-digests.json` preserves the exact sizes and SHA-256 digests of
all 42 omitted compiled output parts and binds them to the accepted ZIP.

## What survives artifact expiration

Git stores this metadata packet and the output digests; it does not store the
compiled `.olean`, private/server, `.ir`, `.ilean`, or signature output parts.
The original binary outputs were checked in the full-ZIP review and remain in
the GitHub artifact, which the workflow requests for 14 days. Provider artifact
ID: `16003870849`. Recorded provider expiration: `2026-12-20T18:46:58Z`.
The packager creates no permanent binary backup. After the hosted artifact and
any separately retained exact download are unavailable, this packet cannot
reconstruct the original ZIP or rehash the omitted output bytes.

A later metadata check verifies the retained original bytes, full metadata
coverage, owned receipts/logs, audit rows, output-digest links, and the recorded
provider/independent acceptance. It does not reauthenticate GitHub live, replay
Lean, or convert inherited project and external caches into fresh proof checks.
The original hosted ZIP contained the 42 owned output parts; it did not contain
the complete inherited project/external binary cache either.

Run the retained-metadata check from this directory:

```sh
python3 review/pack_continuity_evidence.py --verify . \
  --helper-commit 3e4754cbdc796cad54650523c4ddea15cf7d8990 --run-id 47685872804
```

While the exact original ZIP is available, repeat the stronger original check:

```sh
python3 review/verify_candidate.py /path/to/evidence.zip \
  --repo /path/to/unit-vector-flows-lean \
  --provider review/provider-metadata.json \
  --proof 3ef4622c4de235583424cc1261a04d03568de9b0 \
  --helper-commit 3e4754cbdc796cad54650523c4ddea15cf7d8990 \
  --run-id 47685872804 --job-id 146197137525 --workflow-id 443076775 \
  --output /path/to/new-full-archive-review.json
```

That check also needs the immutable proof, baseline, and helper Git objects.
Fresh compilation can be attempted from their pinned source/configuration,
official compiler identity and package revisions, using the exact retained
commands and published workflow. It requires obtaining or rebuilding the
dependencies and does not promise byte-identical future output artifacts.

Four original geometric implementations establish full-square physical
continuity, including the consumer for smaller actual coordinate neighborhoods.
The two coherent-family bridges then use C.continuous_carried and the literal
C.regionalZero / C.toRegionalFamily projections, preserving the original
packets, offsets, corrections, branch geometry, source gauges and neck.
They prove the exact continuity and compact-escape application statements for
the same supplied C. Escape preserves the supplied nonstationarity threshold
and witnesses, increasing only the eventual neck. A companion derives a common
nonstationarity threshold without changing that neighboring action's status.

The separate statement review, `f724b48ebf359b6b1510c0fcba108cd6accdf8182c8f8e49ac7d6b2086b8187a`, is retained as
`review/coherent-bridges-and-producer-upstream-discharged.md`. It binds the same-C
consumer proof and the separately published upstream inverse/coherent-family
construction. This durable package records source-proof and artifact scope;
it does not choose blueprint statuses. The guarded integrator checks an explicit
latest-main pin, preserves every contract and direct prerequisite, and records
the actual two application status decisions only in its integration receipt.
A remaining reviewed recovery/nonstationarity input gives its exact Conditional
clause; all direct inputs Proved gives Proved without conditionalOn. No adjacent
action is changed. The intrinsic consumer implications acquire no new analytic
premise, and this artifact does not claim fresh compilation of the separate
upstream inverse. No injectivity, fullness or collar conclusion follows.
The first generic compact-escape proof and its acceptance remain unchanged.
