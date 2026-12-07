# Retained continuation readout evidence

This bundle records the scoped five-root contribution accepted by the preserved independent review. The mathematical action remains Open. The full audit and original compiler logs are retained.

## Preserved evidence

All five raw owned receipts and logs, all 2,226 prerequisite receipts and logs, referenced retry histories, all 36 recursive source-certificate rows, all fifteen executed controls, full actual parser/import graphs, source/configuration pins, complete checkpoint inventory and provider records, independently frozen live run/main-ancestry observations, and reconstruction/review provenance are preserved losslessly. The two prerequisite reports are byte-identical; one complete XZ payload restores either original name. Every compressed payload uses XZ preset 4 with CRC64 and was round-trip checked. Large compressed streams are split into deterministic pieces no larger than 4 MiB, with the exact concatenated hash recorded.

## Verification boundaries

Source, receipt, direct-import inventory, recursive-certificate, and audit evidence can be replayed from the preserved inputs. Actual Lean output part bytes are not included. Their complete hashes and provider identities remain in the raw artifact manifest, original checkpoint inventory, and owned-output index. Re-running the original full ZIP consumer also rechecks actual output bytes and therefore requires the original provider ZIP/output bytes. If those artifacts expire, hashes alone do not replace those bytes; fresh compilation would produce a new evidence record. Provider snapshots here are authenticated historical observations, not promises of future download availability.

## Materialize for inspection or replay

Use the independently recorded `bundle-index.json` SHA256 with:

```text
python3 stage_durable_reconstructed.py materialize --bundle BUNDLE_DIRECTORY --index-sha256 EXPECTED_INDEX_SHA256 --output NEW_DIRECTORY
```

Materialization authenticates every stored file/chunk, rechecks every XZ/TAR round trip, and writes raw evidence plus a relocated expectation and the exact independent verifier. It does not invoke a compiler or verifier. With the original provider ZIP available, the printed consumer command can be run separately. The relocated expectation only changes input paths; the original expectation remains byte-identical.

`bundle-index.json` lists every payload file. It excludes itself and its detached SHA256 sidecar to avoid a self-referential hash. The externally recorded index hash anchors the complete bundle.
