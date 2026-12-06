# Independent review of the compact-escape durable evidence packager

Reviewer: `/root/frontier_review`, independently of the packager author. **PASS for source gates, byte preservation, output scope and stated verification limits.** This is a transport/preservation review, not compiler or full-archive acceptance. No real archive was packed or accepted.

Reviewed packager: `build/pack_escape_evidence.py`, SHA256 `97d6741978169103fc8cc11193c9896ed51de8a36b86fe41ae7c6030354d6703`.

## Acceptance boundary

Packing requires the actual ZIP matching the recorded authenticated provider digest and size; the frozen full-ZIP verifier's successful result at SHA `3f7ca85687d801e528504f1c20b6ef11f3fe45f36299aefac06537660d1819da`; and a separate independent final-artifact acceptance binding that result, ZIP, run, proof commit, verifier and report bytes. The exact proof `7660e3b31cee04c668e2c07e58f6f3dd16ac57f6`, helper `5be5b74eab21626d21782a3aa2dc1f89041486cb`, run `47662202030`, attempt 1, workflow path, job identity and successful provider steps are checked. Synthetic workflow-merge identity is linked to the original candidate and owned receipts.

The packager consumes those previously completed approvals; it does not manufacture them, execute Lean or substitute its own metadata checks for full-ZIP acceptance. Its metadata-only verification result explicitly describes itself as a retained record of prior acceptance.

## Original-byte and inventory preservation

The original manifest must bind the complete original file inventory. ZIP duplicate names, symlinks and unsafe/noncanonical paths are rejected. The only omitted entries are the exact thirty compiled output parts from the five owned roots. Before omission, every such part is reread from the actual ZIP and its size and SHA256 are compared with the original manifest.

Every other original file, including the original manifest, project receipts/logs and failed-attempt histories, source/configuration snapshots, import closure, source-replay records and external provenance/inventories, is retained byte-for-byte through base64 JSON Lines. Original receipts and logs are not reserialized. Each decoded member is checked against its original length/digest, and the complete retained set must equal the original manifest minus precisely those thirty outputs. Unexpected nonmetadata entries fail rather than being silently dropped.

The gzip byte stream is stored in ordered parts of at most 1 MiB. The transport manifest checks part order, exact size/digest and combined size/digest. The outer durable index checks the complete fixed file inventory, every durable file, original ZIP/manifest identities and approval records. Five original owned receipts and five logs are additionally stored plainly; the extracted audit rows and origin summaries must agree with the original audit log. All four audit origins and thirteen exact public theorem heads are checked, including owner/kind/export markers, private counts and standard-three recursive axioms.

The owned receipt checks retain the direct strict recipe `-j1 -M10000 -DwarningAsError=true`, actual original source/compiler digests, same-run freshness windows, unchanged source/import snapshots and all six output digests per root. Owned retries are rejected. The retained closure must contain all project receipt/log pairs and the exact complementary external inventory. The frozen full-ZIP verifier and prior acceptance remain the authority for the full inherited dependency/resource review.

## Filesystem scope

The output is a caller-specified **new** directory; the intended invocation uses the owned `blueprint/evidence/native-trine-regional-escape/durable` subtree. Existing output directories and symlink outputs are rejected. Files are created exclusively in a new sibling staging directory, the complete metadata verifier runs there, and only then is the directory renamed into place. A second nonexistence check precedes that rename. Failures remove only that staging directory. Existing reviews, proof sources, metadata and other evidence directories are not edited. No original ZIP paths are extracted into the repository.

## Honest later-verification limits

The README and machine-readable index explicitly state that compiled binaries are not kept in Git, the hosted workflow requests 14-day retention, and the packet cannot reconstruct the original ZIP or rehash omitted binaries after exact downloads are unavailable. The metadata verifier checks stored provider observations; it does not reauthenticate GitHub live, rerun Lean or turn inherited caches into fresh proof checks. Repeating the stronger original verifier requires the original ZIP and immutable proof/baseline/helper Git objects. Fresh compilation needs the pinned dependencies and does not promise byte-identical future artifacts. These limits accurately match the implementation.

## Narrow check reproduced

I inspected and independently reran only `build/check_escape_packager_transport.py`, SHA256 `8848a4da38e195933ecd8295886dce89d3fed4360600cf4ab81d8661e803521b`. It pins the reviewed packager hash, loads its definitions without running its main entry point, exercises a gzip roundtrip across more than two bounded parts, rejects a changed part and five unsafe paths, checks the five-root/thirty-output inventory, and removes only its own temporary directory. It does not call packing or archive-acceptance functions and supplies no real archive/provider input.

All checks passed. Result: `build/packager-transport-check.json`, SHA256 `0f9572faa62bc7e6d6a42dcbf98aa255dffc2a473210d68e80fa63e5943e0f24`. Python static parsing also passed. No remaining concrete defect was identified in the reviewed packager. Actual packaging must still wait for the real full-ZIP and separate independent acceptance, and the resulting durable packet must pass its own recorded metadata verification.
