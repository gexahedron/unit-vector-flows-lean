# Independent review of the exact import-facet diagnostic auditor

Review date: 2026-12-10. Reviewer: coordination_review.
Result: PASS for the source-defined diagnostic scope and the supplied executed synthetic-test evidence. No actual producer receipt, cached-source admission, Lean audit, or mathematical action is accepted by this review.

## Exact reviewed inputs

| Item | Git blob | Bytes | SHA-256 |
| --- | --- | ---: | --- |
| audit-import-facets.py | 7e3b0a27d5efe9737eff31e224b764ff89a0e95f | 25068 | 5d5f3f7868214f4dd134bfc1a1363b683d0063fe414f50fbb86d14a037619b07 |
| test-import-facets.py | 7c7e729d6b7214d6fe37fde5cd1c5d61287a12e6 | 15481 | 9479891cb6b6e2d234829467d40e60041cc399ba45fa032b4bc823fb46b39304 |
| Complete synthetic execution receipt | a9f34108499bc7fb4c58ad946e429285f35af9e0 | 9464 | cea343877c4c9387893a15a065bf913082e33af0a599015b832b0b969526ee0b |
| Author/source-requirement review | cbc6d7801fa304b88f8f5ab900f1d69d31ec7cc1 | 12324 | d4952f807d05dfbc9ae81e3a8bed55152d9208f92702d07f2ad7b05bd52af5b1 |
| tools/lean/ci.py | e54aab6a61d786c96d0ea94301f92240e4296ae5 | 29604 | 8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be |
| tools/lean/lean_gate.py | 6ca3bf0ddf9629f721a4c1c494534d33da641d4b | 1401 | 83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e |
| Reviewed V2 receiver | a5ed2e83cc814538c9e3d9228a87deb4ff95a7ff | 36799 | 963eac162777b8fa7af381b612fde3d1546cfce7edc5b3bbdd6b546059420162 |

I independently fetched all seven immutable bodies, read the full auditor and tests, and recomputed every size and SHA-256 above in the cloud JavaScript runtime using the previously reviewed hashing implementation. All matched. I compared the operative joins directly with the pinned controller, gate, and receiver, rather than relying only on the author review.

## Controller-to-report correspondence

The controller's dependency_artifacts hashes each reported dependency and every existing module.* sibling of a .olean. The auditor preserves every imports_sha256 entry; it does not replace the real imported set with a six-facet approximation. The six-facet condition applies to the 110 freshly compiled output records, matching the already reviewed final receiver's successful-output condition.

For each record, the auditor independently derives the repository prefix from the complete JainFirst/... .lean source argument and the fresh prefix from both complete -o and -i paths. All 110 records must agree on those prefixes, compiler and gate. Its expected default-state layout, nine compiler-command arguments, strict warning flag, thread flag and preserved gate arguments agree with the pinned ci.py. The gate itself forwards those arguments to JAIN_REAL_LEAN and applies the same resource flags. The report explicitly does not claim a separately serialized runtime gate-body hash.

The ABI calculation matches ci.py's SHA-256 of Python's default json.dumps(identity, sort_keys=True), truncated to 32 hexadecimal characters. The producer-source interpretation names historical candidate d96f50ea89b6ca27d04ab234fdf81bcfe17abf34; actual run/head/integration identity is separately read from the final original pins. A later candidate is within this interpretation only while these exact controller/gate sources and the reviewed default layout remain unchanged.

## Exact joins and retained limitations

All 660 fresh output paths are indexed by their full original absolute producer paths and tied to their exact original checkpoint inventory entries. A fresh import must match the output hash and inventory hash and originate in an earlier passed record. Same-record or later-record references, missing inventory agreement and fresh/borrowed overlaps remain unresolved.

Borrowed imports join only to the exact strict-inherited target key. For a target F/t, the expected original source is exactly P/.lake/build/lib/lean/t. The recorded borrowed hash must equal the import hash. Exclusion of a planned module's output family uses its complete parent directory and filename prefix; similarly named modules and child-module directories are not confused. All borrowed records remain in the report, including unimported ones and their structural problems.

This matches fresh_project_namespace: it borrows nonplanned JainFirst files, records original source/target hashes, excludes every planned full module.* family, and removes borrowed links in its finally block. pack also excludes nonplanned strict bodies. Their absence from the checkpoint is therefore expected. The auditor never uses a basename search or a same-digest cache entry to invent a source/module identity.

External library contexts are explicitly attributed information. The two automatically derived toolchain roots are qualified only by the recorded compiler path/hash and the controller's overlay construction. Optional package/toolchain contexts retain caller attribution and an input-file hash; the code does not convert them into accepted source recipes. Overlapping matching contexts, unregistered fresh paths, direct project-build bypasses, unsafe aliases and unmatched paths remain visible. A package path lacking a supplied exact context can remain unresolved without creating a new build or approval requirement.

The loader binds the selected original metadata to the receiver export hashes and byte sizes, and the run documents to the original checkpoint inventory. It requires the original complete fresh-pass summary and consistent producer/pin identities. These are relational checks on already authenticated receiver output, not authentication of the receiver execution itself. The code says this explicitly and retains the actual input hashes.

## Executed synthetic evidence and review limits

The supplied receipt contains all original output from an initial run and a final run. I independently rehashed both output strings and verified their byte counts:

- Initial output: 2951 bytes, SHA-256 354777ab7b87e48c7c2269780af593faf3a101fae29f517fff04d14569c60be6, exit 1.
- Final output: 2087 bytes, SHA-256 a82e2fbb6c197f1e3f87467ffbc8b72d1f8749ce325a33fd8f9e4eb8c8ff45c2, exit 0.

The 11 named methods in the actual test source agree with the final output. Their meaningful checks cover 110 roots/660 outputs, fresh/import/inventory mismatches, predecessor order, bookkeeping siblings, exact borrowed source paths, planned-family overlap, equal hashes or basenames at unrelated paths, project bypasses, traversal aliases, ambiguous external context, command/scope mutation, original byte bindings, and exclusive output creation. Integer metadata uses Python arbitrary-precision integers and decimal values use Decimal; duplicate JSON keys and non-JSON numeric constants are rejected. Lean audit text and fingerprints are outside this tool's scope.

The preserved initial failure was a zero-count report presentation assertion. The documented correction emits all four classification categories, including zero values; no join condition was weakened. The final suite's deliberate existing-output error is retained as expected negative-test output.

My executor was unavailable during this independent review. I therefore reviewed and rehashed the supplied executed Python receipt, but do not claim an independent Python rerun. No new test, producer run, compiler invocation, artifact download or branch mutation was performed for this review.

## Decision and actual-use boundary

The program is suitable for the planned diagnostic reconciliation. Exit 0 means that a bounded diagnostic report was written, even when relationships remain unresolved. Exit 2 reports inputs/layout/scope or I/O problems that prevent such a report. proof_acceptance stays not-assessed and additional_acceptance_policy stays none.

Actual use still needs the real completed receiver inputs and the independently reviewed producer source/control identity. The resulting full-path/hash joins supplement the repository's existing Lake/config/compiler provenance, recursive axiom audit and original-contract review. They neither replace those checks nor introduce a universal per-import source-to-CAS ledger requirement. Source-level review of this auditor is not a fresh Lean pass and is not closure of the native-continuity action.
