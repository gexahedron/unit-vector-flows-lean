# Geometry metadata reintegration: 9df source review and helper preflight

## Scope and status

This is a source-only preflight for a disposable read-only hosted job. It has not run. It introduces no new mathematical or compiler acceptance rule and does not commit, push, create refs, or update PR100/main. The coordinator will reconstruct and inspect exact output bytes from the job log before publishing an integration tree.

The accepted mathematical package remains commit 8bf6d8b0b6b11dd8619d830125db55b745bd0b60, whose compiler provenance is f1fcd301b87de447b7443ea20cfeda11ec55df67 and the already reviewed run 47956577981. The new metadata baseline is 9df401e25f9ed065e8298a6f724fd90acf98836d, tree e49d1b8a322dcc37abc3a5d0bd70eac22c1e2e31.

Draft source blobs, each read back exactly:
- ci/reintegration/reintegrate_geometry_f409.py: 20233f0cc45db6804e1276f22729cec0861efa7e; 21,010 bytes.
- .github/workflows/jain-f409-geometry-metadata-reintegration.yml: 7e66f73b1b8ac468f9f623822e69798545794990; 2,154 bytes.

The workflow is guarded to the same repository and the exact helper branch codex/reintegrate-geometry-metadata-20261208-f409. Permissions are contents:read. All three checkouts disable persistent credentials. There is no workflow token in the Python environment and no ref-writing code. Existing jobs and their concurrency groups remain untouched.

## Upstream deltas reviewed independently

The complete GitHub comparison from 531e892bf4fa3e5dcfe5db0651ff85b6f3255bbd to c3ea203523d226eae490d6baa112267595a17d2f reports two commits and 88 changed paths: 71 added Lean files and zero modified or removed existing Lean files. The next complete comparison from c3ea203523d226eae490d6baa112267595a17d2f to 9df401e25f9ed065e8298a6f724fd90acf98836d reports three commits and 33 changed paths: 16 added Lean files and zero modified or removed existing Lean files. Neither delta changes the manuscript or lean-toolchain/lakefile.toml/lake-manifest.json.

I fetched the complete milestone records at all three immutable snapshots. The first delta changes only continuation-maps--breaking-preglue among active nodes. The second changes only continuation-maps--central-level-chord-ends. Both owned nodes, ordinary-low-dimensional-compactification--native-geometry and --base-index-two-breaking, are unchanged and Open across both deltas. All nine distinct prerequisites remain unchanged and Proved. Both active owned coordination paragraphs are also unchanged at 9df; the new peer claims must be preserved.

The latest graph has 791 nodes and 2,320 arrows, with 572 Proved, 216 Open and 3 Conditional nodes. Its milestone blob is 7b62bfd7ba4fda2ec05666c6859b9dc48efc5050. The original geometry action digest remains 756ce6ef28317790517303625162df638079c6bc406d420c70c918b52c5d8ec7. The helper starts from this new graph and retains its frozen files; copying either old graph wholesale would be incorrect.

The final source delta from the reviewed c3 draft changes only MAIN, MAIN_TREE, RUN_PREFIX, the corresponding workflow checkout/concurrency/artifact labels, and the independently requested ordered-inventory comparison list(current) == list(prior). Inverting precisely those replacements recovers the previous control strings exactly. The accepted package, mathematical proof, acceptance envelope and original metadata helper are unchanged.

## Exact existing commands

The orchestrator copies only the five accepted geometry Lean sources, the unique single-action contribution manifest, the accepted geometry evidence directory, its top-level Markdown note and source-recovery JSON. Package entries are checked against their actual Git blob IDs. Existing main paths may not be overwritten by this copy.

The already accepted metadata helper is reused unchanged:
blueprint/evidence/retained-unary-geometry-f409/metadata-integration-helper.py
Git blob e93444f27aad25bffcafb1fa015cfc4208aa249c
SHA256 f1d60b8ad1c4922d17816bb380c689226704164cf38d840e859d3940db255be7.

It is invoked with the exact 9df HEAD, original accepted acceptance.json, --accept-reviewed-evidence and --apply. It performs its existing original-Open-node, source/evidence hash, prerequisite, inverse-metadata-delta and frozen-layout checks. Its compiler provenance remains f1; metadataBaseCommit becomes 9df.

The next command is the actual 9df python3 -B blueprint/build.py, with neither --freeze nor --relayout. That builder's Git blob is ab5c36853cf263b5d3e3b8d00fbec0909bb3b6f7. No alternative renderer or simulated build is substituted.

After execution the orchestrator checks both entire milestone/catalogue node inventories and their original order, changes only the geometry node's allowed status/files/evidence fields, preserves BASE Open, compares all four frozen files byte-for-byte against 9df, and checks the inverse of the sole owned coordination-paragraph replacement. All accepted copied source/evidence blobs must remain exact. Existing Lean sources in the accepted package and all root configurations are also compared with the current main tree before any integration.

Actual helper output, actual blueprint builder output and the 9df integration review become new additive evidence files. A complete export includes the hash of each, including the review itself. The old accepted packet and its historical integration note remain byte-identical historical evidence.

## Bounded lossless transport

The complete compact ensure_ascii=True export JSON is limited to 2 MiB. It is emitted only after every integration/build/check succeeds. Numbered F409_EXPORT_CHUNK log lines each carry at most 32 KiB of base64 payload; BEGIN/END markers bind exact raw JSON bytes, chunk count and SHA256. Failure emits F409_FAILURE, not a complete success envelope. A small Actions artifact preserves the same export and actual command logs as an additional transport.

Each changed file row names its repository path, mode, exact prior Git blob (or null for a new file), after byte size, after SHA256 and after Git blob. If its exact output already exists in the accepted immutable package, the row references that existing Git blob and emits no file content. Thus the large existing evidence parts are never copied into logs.

For new text, operations have exactly one of these forms:
- copy: [startLine, endLine], using the pinned before text's Python str.splitlines(keepends=True), zero-based with an exclusive end.
- insert: [complete strings], concatenated literally in order.
- copy16: [start, end], zero-based UTF-16 code-unit offsets into the entire pinned before text, with an exclusive end.

The existing builder embeds minified blueprint JSON on one very long HTML line. A plain line-only insertion could exceed the bound. Only a large changed line region uses delimiter/string-preserving token SequenceMatcher and the approved copy16 operation. Python computes cumulative UTF-16 prefix lengths at complete token boundaries. Every copy16 is strictly decoded from UTF-16 during independent local reconstruction, rejecting a split surrogate pair. The reconstructed full UTF-8 result must equal the actual built bytes before a row is exported.

The coordinator can apply copy16 with exact JS String.slice, rejecting out-of-range or split-surrogate boundaries. No codepoint-array allocation is needed. Before/after Git blobs, complete after SHA256 and bytes remain mandatory root-side checks. The source of all copied spans is the immutable 9df file, never a previously reconstructed or unverified file.

## Acceptance boundary

These checks preserve the original accepted proof and current peer graph; they do not grant new Lean acceptance. Root review, actual hosted success, exact log/export reconstruction, returned create_blob identity checks, final changed-file/action/frozen review and coordinator-controlled publication remain separate steps. No existing run has been cancelled or modified.
