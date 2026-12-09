# Independent review: native limit dependency-cache exporter

Reviewer: /root/paper_audit. Review covers the exact controller workflow, exporter and request below. Approval is to publish/run this read-only dependency-progress recovery; it is not proof acceptance, a source build result, or authorization to trust the returned archive without local qualification.

## Reviewed inputs

- `native-limit-cache-export-ba51.yml`: SHA256 `e39c5e478fdb7adc59538f2923579ccfe060cb1a48f193e4ab708f5fad392307`.
- `native_limit_cache_export_ba51.py`: SHA256 `80a4a69ac9fad997c0954ddbab6910c2eeece19939d92381a5f8bdcb9af6bce8`.
- `native-limit-cache-request-ba51.json`: SHA256 `581baee691b474532521b4cee2e1c6084a48a717225f9e50ccaf0f6059844c7b`.

## Result

No blocking safety or provenance issue was found for the exact reviewed workflow and request. The script parses as Python, the workflow parses as YAML, all 902 requested module names have ordinary JainFirst module syntax, and all 902 recorded source SHA256 values match the current exact local repository sources. The pinned compiler SHA256 matches the actual qualified Lean 4.36.0 binary.

## No-build boundary

Both hydration and the mandatory successful validation use standard Lake with `--rehash --no-build`. The installed Lake help states that `--rehash` hashes actual files instead of trusting `.hash` metadata, and `--no-build` exits when a required build target is not up to date. The validation additionally requires `--wfail` and explicitly targets every exported `.olean` module. Initial hydration may fail because owned or missing targets are unbuilt; no output is accepted on that basis. Export proceeds only after the second cache-only validation succeeds for every candidate. A stale candidate causes fail-closed validation, potentially reducing recoverable progress but not falsely accepting it.

The setup command `lake exe cache get` may build the official mathlib cache executable if needed; the no-build guarantee concerns the requested project proof targets. Its outputs are not treated as fresh action proof evidence. The request excludes every owned NativeLimitUniqueness module, and the index labels all recovered results as compatible dependency progress with no proof acceptance.

## Provenance and compatibility

The proof checkout is pinned to aa6b3223efe3e1b0db53cac93d83e781b91d5815 and is checked against both the request and JAIN_PROOF_SHA. The successful official-main checkpoint is bound to repository, run 48169698680, attempt 1, push event, main branch, exact producer source 8dff0128950400292d98f16e584be93e058ac31e and lean-ci.yml. The common restore tool validates archive digest, complete member inventory, per-file hashes, exact compiler/platform/configuration identity, allowed cache/run paths, and rejects links, traversal and conflicting destinations. The exporter separately records exact locked package commits, clean package trees, configuration hashes, exact compiler hash, source hashes and compiler-parsed import-artifact hashes.

Each exported module must have the complete six-artifact runtime family. Source/import/output hashes are rechecked before packaging, and the final index binds every archive member and every packet hash. The current qualified compiler produces that six-artifact family, including .ir.sig. Local extraction must still verify the returned index against the actual workflow run and recompute packet/member/source/import identities before installing into the owned qualified namespace.

## Write and credential scope

The workflow uses contents:read and actions:read, checks out with persisted credentials disabled, and only downloads the named known repository artifact, restores into the job workspace, runs locked toolchain/cache preparation, and uploads bounded dependency packets plus provenance logs. It does not push, merge, alter repository settings, message collaborators, or write beyond its ephemeral runner workspace and build-artifact publication. No credentials or environment dumps are included in the exported payload. The archive payload paths derive from the reviewed fixed module list and consist only of requested sources, runtime artifacts and traces.

The 100 MiB uncompressed packet grouping and maximum 16 packets impose a predictable export budget; oversize individual artifacts or excess groups fail before successful index emission. The artifact uploader uses compression-level zero for the already-compressed packets. Fourteen-day retention is explicit.

## Acceptance limits

This exporter can safely be published and run for cache recovery under the user’s existing repository/build-evidence authorization. A successful export still does not establish that the owned source, native adapters, nativeConv consumer, exhaustive audit, or full action is kernel-checked. Those require exact source checks in the resulting qualified environment and the independent final acceptance gates.
