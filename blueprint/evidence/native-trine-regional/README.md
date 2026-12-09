# Durable regional-trine compiler evidence

This directory records the independently authenticated successful verification
of proof source e9d12aaa4fbbfe8aa7a3df3a023ee52034ec92ec. It preserves all original non-binary evidence bytes,
including every project dependency receipt/log/history, complete source and
external-output inventories, configuration snapshots, the recursive replay
policy/results, bootstrap provenance, and the original ZIP manifest.

The 12 owned receipts/logs and the exhaustive actual-origin audit are also
stored plainly for inspection. Provider run/job/artifact metadata and the
independent full-ZIP verification result are in `review/`. The hosted artifact
URL is a convenience; these records remain available after its expiration.

The ordered binary files in `original-metadata.json.gz.parts/` are at most
1 MiB each. `original-metadata-parts.json` records every part's size and SHA-256,
and the size and SHA-256 of their exact concatenation. The standalone verifier
checks these identities and reassembles the gzip in a temporary file; no large
connector upload or permanently reassembled file is required.

The concatenation is deterministic gzip-compressed JSON. Each entry
stores its original path, byte count, SHA-256 and exact bytes as base64. This
preserves the original receipt/log hashes without reserializing their contents.
All original ZIP entries are retained except the 72 compiled output parts.
Their complete byte counts and hashes are preserved in both the original
manifest and `compiled-output-digests.json`, and their actual bytes were checked
by the recorded full-ZIP review. This metadata packet does not contain those
binaries and does not claim that a later metadata-only check replays Lean.

To validate the retained packet's hashes, complete metadata coverage, exact
owned receipts/logs, output-digest bindings and audit inventory:

    python3 review/pack_regional_evidence.py --verify .

To repeat the stronger original archive check when the exact ZIP is available:

    python3 review/verify_regional_candidate.py /path/to/evidence.zip \
      --repo /path/to/unit-vector-flows-lean \
      --provider review/provider-metadata.json

That check also reconstructs the exact source DAG from the immutable proof
commit and its recorded baseline. The repository must have both git objects.
Fresh compilation can be reproduced from the pinned proof commit, official
Lean archive/compiler identity and package revisions, using the exact commands
retained in the receipts and the published verification workflow. The metadata
verifier alone is not a replacement for fresh compilation.

The source result establishes regional-zero implications and consequences of
a supplied finite family. It does not construct the coherent correction family,
and the seven broad coherent-family blueprint actions remain Open.
