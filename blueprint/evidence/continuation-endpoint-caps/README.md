# Accepted continuation endpoint-cap evidence

Proof source: `3f8e92f3e27edf3357334fc02b6495330cfaf463`. Reviewed helper: `bf30ba2383dc7f624148f861c7e22d18ffd1a4ff`.
Provider run: `47827148250`. The independent acceptance and provider observation
are retained in `review/`. This packet preserves all 18 fresh strict compiler
receipts, their logs, all 108 owned output byte strings, the complete 17-origin /
97-public-head recursive axiom audit, exact source/helper bytes, and the inherited
project-receipt and external-cache metadata boundary.

The original-byte stream is deterministic base64 JSONL inside a gzip stream split
into bounded parts. To verify and reconstruct it, run:

```sh
python3 review/pack_endpoint_evidence.py --verify . --extract /path/to/new-directory
```

The default verification only streams and rehashes the entries. `--extract` writes
all retained original byte strings into a new directory. All omitted files are
operational transport/queue logs listed with their original digests in
`omitted-operational-logs.json`. Per-module compiler logs are retained verbatim.
No raw provider job logs or signed artifact download URLs are part of this packet.

The external cache is an inherited foundation; this record does not claim a fresh
rebuild of Lean, Mathlib, Tau Ceti or all inherited project dependencies. Successful
endpoint constructions do not themselves establish the remaining relative-class,
Maslov, energy or full Jain conjecture statements.
