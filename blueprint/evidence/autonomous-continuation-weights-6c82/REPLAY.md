# Replay the exact quiet-run evidence

The fixed proof source is `3f924377866a9811ab9d4de8891e681ade14f1e9`. The quiet
controller is `3d62684634541edda97a9a5b2bcae3f8805d4b32`, run `48212077138`,
attempt `1`, job `147990568698`. The original blueprint action remains Open.

This directory transports the original inputs losslessly. The two large source
maps are stored as gzip files; the primary job log is also compressed when
present. An original provider ZIP up to 191 KiB stays one file. A larger ZIP is
stored in ordered 128 KiB parts. `packet-inventory.json` gives both stored-file
and complete original-byte hashes and lengths. There is no replacement ZIP,
selected-only checkpoint, or weakened evidence verifier.

## Requirements and source

Use Python 3.11+ and Git. No local Lean, package sources, or compiled cache is
needed to replay the hosted receipts. The source checkout must have proof commit
`3f924377866a9811ab9d4de8891e681ade14f1e9` and base commit
`c952a73b297e3bfbe27fb8a72f28eb74abba758b`. `source-sparse-patterns.txt` selects
the exact 1,802 Lean sources and nine other required files. Historical paths in
the compressed source maps are provenance strings, not replay dependencies.

With `EVIDENCE` set to this directory's absolute path and `PROOF_CHECKOUT` an
unused path, a bounded source checkout is:

```sh
git clone --filter=blob:none --depth=1 --no-checkout \
  https://github.com/gexahedron/unit-vector-flows-lean.git "$PROOF_CHECKOUT"
git -C "$PROOF_CHECKOUT" fetch --filter=blob:none --depth=1 origin \
  3f924377866a9811ab9d4de8891e681ade14f1e9 \
  c952a73b297e3bfbe27fb8a72f28eb74abba758b
git -C "$PROOF_CHECKOUT" sparse-checkout set --no-cone --stdin \
  < "$EVIDENCE/source-sparse-patterns.txt"
git -C "$PROOF_CHECKOUT" checkout --detach \
  3f924377866a9811ab9d4de8891e681ade14f1e9
```

## Full replay

Choose unused `REPLAY_OUTPUT` and `REPLAY_REPORT` paths outside the bundle and
source checkout. The report's parent is the default temporary workspace:

```sh
python3 "$EVIDENCE/replay.py" --repo "$PROOF_CHECKOUT" \
  --output "$REPLAY_OUTPUT" --report "$REPLAY_REPORT"
```

The launcher checks bounded stored parts, restores exact original bytes in an
external temporary directory, verifies their complete hashes and sizes, and
calls the unchanged quiet verifier with every path argument explicit. Gzip data
must stay below its declared decoded bound. ZIP parts must have the exact order,
boundaries, part hashes, total length, and whole-original-ZIP hash. The frozen
verifier independently repeats the provider ZIP size/digest check against the
authenticated primary artifact record before its original extraction and proof
gates. Temporary materialized inputs are removed afterward; verified output and
the report remain at the requested external paths.

Add `--work-dir` to choose another external temporary parent. Allow space for the
restored original inputs, plus the frozen verifier's extraction budget: its outer
file sum, up to 512 MiB of checkpoint contents, and a 64 MiB reserve. The stored
provider ZIP parts are the only durable copy of that archive; extracted outputs
and temporary reconstruction need not be committed again.

Full proof evidence requires the frozen verifier's exit zero and report fields
`accepted: true` and `status: full-autonomous-coefficient-theorem-evidence-accepted`.
`--preflight` checks source/transport identity only and reports `accepted: false`.
`--show-command` prints a preview without invoking the proof reviewer. Transport
preparation failures return one and never grant acceptance. The frozen verifier
can exceptionally return two after publishing verified output if writing the
external report fails; inspect its diagnostic and output `acceptance.json`.

The transport inventory itself does not assert proof acceptance. Only the actual
independent `verification.json` records that result. Historical cache metadata,
native cache qualification, and fresh compiler/audit evidence retain their
separate scopes. The quiet verifier's published release pins changed; its full
proof gate remains byte-for-byte function-identical to the reviewed v2 gate.
