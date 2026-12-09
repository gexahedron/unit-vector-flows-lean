# Independent source review of the evidence-reader workflow template

Reviewer: /root/paper_audit. Date: 9 December 2026.
Reviewed unreferenced draft commit: dea04ec1711a1baccf3817d5d55cb4f81632192d.
Workflow path: .github/workflows/native-limit-evidence-review-ba51.yml.
Workflow Git blob: a2a4ac7182646ef7a093a0133c8a07f79ba67e50.
Checker path: tools/lean/verify_native_limit_evidence_ba51.py.
Checker Git blob: 79717635a650a9ec9347be5f6e57d5c3c415975e.
Pinned checker SHA256: 1d0ef3fb1599242c63b546428b22fd6e2cca79a23150317a3c7f112645d80524.

This is a read-only source review of the exact GitHub draft and its unchanged reviewed checker. The shared execution workspace was offline, so this report does not claim to have executed YAML, bash or Python syntax checks locally. The source was inspected directly through the GitHub connector. The draft's producer/proof/artifact fields remain placeholders, and no acceptance is inferred from this review. Concrete final pins must be reviewed before publication.

## Source and checker identity

The workflow first checks out the controller, copies the checker into RUNNER_TEMP, checks its exact pinned SHA256 and parses its Python source. It then checks out the separate exact proof commit with persisted credentials disabled. Thus the checker survives the proof checkout without substituting a helper from a different proof tree.

The proof checkout is compared with both the expected full commit SHA and expected tree SHA. The full set of tracked source paths must equal the provider binding's source_sha256_before keys, and every tracked file is hashed and compared. Every archived bound source is additionally compared byte for byte with that proof checkout. This verifies all proof-source identity, not merely the 29 contribution files or a matching branch name.

## Original provider authentication

The workflow reads provider run, job and artifact metadata. It binds the exact run/attempt, controller head, verification branch, workflow path, push event and completed status. The selected job must belong to that run and show successful source binding, complete fresh contribution compilation, unchanged-input verification and diagnostic upload.

The selected artifact must be unexpired and have the exact expected name, run identity, controller head and provider digest. The untouched downloaded ZIP is checked against that exact SHA256 and provider byte size before extraction. No extracted index is allowed to supply a replacement producer identity or digest.

These checks concern the required proof steps. The template does not infer a theorem from merely seeing a successful unrelated job or a pre-existing artifact. The unchanged checker must subsequently validate the full actual contribution evidence.

## Extraction and path scope

The archive extraction rejects duplicate ZIP names, absolute paths, parent traversal components, backslashes and symlinks. It bounds each member to 256MiB and the total declared uncompressed payload to 1GiB. Extraction is confined to the new independent-review artifact directory. Exactly one of the two expected source-bound state layouts must be present.

The checker then verifies the manifest against the original bound sources, the complete expected set of 28 implementation origins plus one audit root, all 29 fresh records, six output facets for every root, source/import/output/log hashes, absence of cached owned imports, compiler/package identities, warning-failure mode, and all actual-origin audit rows with the 114 required public heads and allowed recursive axioms. The checker source is unchanged in this workflow.

## Permissions and permanent evidence transfer

Permissions are contents:read and actions:read; checkout credentials are not persisted. The workflow does not modify repository refs or send messages. It writes its workspace evidence and uploads explicit review artifacts. Publication of build evidence in this repository was authorized by the user.

After the unchanged checker returns successfully, the workflow records the exact review controller/run, primary artifact ID/digest and checker hash, while explicitly retaining the separate mathematical-contract-review requirement.

The optional log transfer preserves the **original provider ZIP bytes**. It limits the archive to 64MiB, reads chunks of at most 192KiB, emits base64 in lines of at most 8192 characters, and records each original chunk's byte count and SHA256 plus the full ZIP byte count/digest. This supplies concrete reassembly checks for authorized permanent evidence publication without fabricating a replacement provider archive.

The transfer-size check occurs after the authenticated-acceptance report is written. Consequently successful permanent transfer must require the final parts inventory and verified full ZIP digest; the acceptance log line alone does not certify transfer completion. A larger archive must use an authenticated artifact-download route instead.

## Verdict and remaining gates

No blocking source-identity, path, digest or permission issue was found in the reviewed template. The exact concrete final producer/proof/job/artifact pins remain to be substituted and independently checked. The primary proof must actually pass its complete fresh compiler and exhaustive audit gates, and the authenticated reader must run successfully on that original artifact, before this mechanism supplies acceptance evidence.

This report approves the reviewed mechanism as a means of independently inspecting source-bound evidence. It does not certify the current proof, claim mathematical-contract acceptance, assert a successful reader run, authorize a ref move, or replace the separate final source review.
