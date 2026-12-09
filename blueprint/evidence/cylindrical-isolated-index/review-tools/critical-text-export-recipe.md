# Critical text evidence export

The exporter preserves raw evidence. It does not decide mathematical acceptance,
declare the lane complete, reinterpret inherited compiler strictness, or invent
audit counts. Root review and the final acceptance certificate remain separate.

Run the plan first, using the immutable proof commit whose owned Lean files match
the working tree:

```bash
python /workspace/scratch/8cfeab54e326/build/package_critical_text.py --proof-commit EXACT_PROOF_COMMIT
```

After the requested targets/audit are accepted, source/evidence writers are idle,
and the final producer-receipt capture has completed, add `--write`. The script
streams a solid `.tar.xz` archive directly under `build/critical-text-exports/`;
it creates no large uncompressed archive or full hosted ZIP extraction. The
64 MiB LZMA dictionary can require several hundred MiB of encoder memory, so
perform the final compression after the local compiler queue is idle.

The archive keeps current and historical local receipts, logs, setup files,
full source/import plans, successful immutable packets, failed attempts, raw
content-addressed input/producer JSON, actual audit logs, provider metadata,
review reports, owned proof source/configuration, and selected raw hosted text.
Local and hosted namespaces stay distinct. Gzip objects are expanded only into
the compression stream; their raw SHA256 identities are verified. Superseded
plans compressed under the recorded storage map reappear at their original raw
archive paths. Original receipt JSON bytes are never rewritten.

By default the latest retained hosted run contributes all its raw text. Use
`--full-hosted-run RUN_ID` explicitly for the final accepted run or current
consumed checkpoint; repeat this option if both, or an older producer run actually
referenced by acceptance, must be preserved in full. Earlier runs retain their
original manifest, top-level preparation/cache/replay/source-closure/policy data,
all logs and source/configuration files, every owned target receipt including
history, and every failed or otherwise non-successful receipt. Every omitted
text member is named with its original size/hash in the export manifest. These
historical selections are labeled diagnostic/provenance subsets, not complete
acceptance packets.

Each hosted ZIP is checked against its retained provider size/digest before its
selected raw text entries are streamed. Original provider manifests are preserved,
including their declarations of binary artifacts omitted from this text-only
archive. The full verified ZIPs and immutable local target binaries remain
separate. Selected text plus a manifest cannot reconstruct the provider ZIP's
bytes: retain the final/current verified ZIP durably separately if a later
reviewer must independently reproduce that transport digest. The local raw
source/closure/receipts/audit evidence does not depend on continued provider
download availability. No assertion that inherited artifacts were freshly or strictly
recompiled is inferred from a successful exit code.

`EXPORT-MANIFEST.json` lists the actual raw bytes/hash of every included entry,
along with its source namespace. Every input file is guarded against changes
during copying. An interrupted or inconsistent export remains `.incomplete`
and gets no completed sidecar. The external sidecar records the completed
archive's byte length/SHA256 and the internal export-manifest SHA256.

The final certificate can embed parsed copies of the actual thirteen owned
receipts, preserving their JSON values and separately recording each original
raw receipt SHA256. The compressed archive retains those raw receipt bytes and
the complete supporting inventories/provenance. Audit row counts must be taken
from the actual successful audit output, never from an anticipated count here.
