# Durable compact-escape compiler evidence

This packet records the previously accepted provider archive for immutable proof
`606d2ee896863f8fd3dd06431d2fc5ab3e766b1f`, workflow helper `680eddf4bf6fe5e58ee7b9fb815a4526b3a94be4`, and
[run 47674423862](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47674423862).
The frozen full-archive verifier was `bd949fd7d3c2160a64932dc0a3543e0b73dc960fdc9d9aa85a92d0ddb6a895fe`. Its authenticated result and
the separate independent final-artifact acceptance are retained in `review/`.
The packager does not grant new compiler acceptance or execute Lean.

## Retained original bytes

Every original ZIP entry except the 30 owned compiled output parts is preserved.
This includes all project receipts, logs and failed-attempt histories, source and
configuration snapshots, the exact import graph, source-replay policy/results,
external source/output inventories, bootstrap provenance, and original manifest.
The original metadata bytes are base64 encoded in streaming JSON Lines and gzip
compressed into ordered files of at most 1 MiB in `original-metadata.jsonl.gz.parts/`.
`original-metadata-parts.json` binds each part and their exact concatenation. `index.json`
binds every durable file, the original ZIP digest, manifest, and prior reviews.
No receipt or log is reserialized inside this original-byte archive.

The five owned receipts/logs are also stored plainly under `owned/`. The actual
four-origin audit, including private and generated declarations, is copied to
`audit/`: 55 declarations and 13 required public
theorem heads. The original audit log remains in the retained byte archive.
`compiled-output-digests.json` preserves the exact sizes and SHA-256 digests of
all 30 omitted compiled output parts and binds them to the accepted ZIP.

## What survives artifact expiration

Git stores this metadata packet and the output digests; it does not store the
compiled `.olean`, private/server, `.ir`, `.ilean`, or signature output parts.
The original binary outputs were checked in the full-ZIP review and remain in
the GitHub artifact, which the workflow requests for 14 days. Provider artifact
ID: `15998786696`. Recorded provider expiration: `2026-12-20T16:46:55Z`.
The packager creates no permanent binary backup. After the hosted artifact and
any separately retained exact download are unavailable, this packet cannot
reconstruct the original ZIP or rehash the omitted output bytes.

A later metadata check verifies the retained original bytes, full metadata
coverage, owned receipts/logs, audit rows, output-digest links, and the recorded
provider/independent acceptance. It does not reauthenticate GitHub live, replay
Lean, or convert inherited project and external caches into fresh proof checks.
The original hosted ZIP contained the 30 owned output parts; it did not contain
the complete inherited project/external binary cache either.

Run the retained-metadata check from this directory:

```sh
python3 review/pack_escape_evidence.py --verify .
```

While the exact original ZIP is available, repeat the stronger original check:

```sh
python3 review/verify_candidate.py /path/to/evidence.zip \
  --repo /path/to/unit-vector-flows-lean \
  --provider review/provider-metadata.json \
  --proof 606d2ee896863f8fd3dd06431d2fc5ab3e766b1f \
  --helper-commit 680eddf4bf6fe5e58ee7b9fb815a4526b3a94be4 \
  --run-id 47674423862 --job-id 146160793389 --workflow-id 443076775 \
  --output /path/to/new-full-archive-review.json
```

That check also needs the immutable proof, baseline, and helper Git objects.
Fresh compilation can be attempted from their pinned source/configuration,
official compiler identity and package revisions, using the exact retained
commands and published workflow. It requires obtaining or rebuilding the
dependencies and does not promise byte-identical future output artifacts.

The source result establishes compact escape for the same supplied original
regional family, with complete-carrier finiteness derived from the same original
packet. It does not construct or attach the coherent correction family C; the
full compact-escape blueprint action remains Open. Continuity additions are not
part of this proof, audit, archive, or acceptance.
