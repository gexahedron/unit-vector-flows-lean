# Independent source review: original-artifact publisher 22d49459

**Verdict: the inactive publisher source and workflow pass this bounded source review. No workflow execution or branch update is approved by the unbound template. A concrete artifact manifest, destination parent and immutable trigger commit remain required.**

## Exact reviewed packet

- Helper: `publish_original_artifact.py`, 20,700 UTF-8 bytes, SHA-256 `22d49459a1cdbd7109c3089594e0c23ad6f6d1a5c7ebe69f40ebb275f42d428a`.
- Workflow: `relative-universal-evidence-publish-f0de.yml`, 2,028 bytes, SHA-256 `f7267ae158c7c054b120038d80b4f9e78fb30e38c0071a3c00824edc92cfc48b`.
- Unbound manifest: 783 bytes, SHA-256 `6a2683355e42ae24791b945d194ff2dc9d785c0251aa1159c4c5d6118c880bee`.
- Source-review packet manifest: SHA-256 `0bfecff1ef3e19dd2b7aec4f693f2b4e168acc7aec82f0c3572d9a8846b41cf4`. I independently hashed all seven listed files against it.

I read the complete helper, workflow and offline-check harness. The original README describes seven-origin preservation; root subsequently authorized preserving the already accepted six-origin ZIP first, with a later separate seven-origin publication. That explanatory scope must be accurate in the concrete publication packet. No helper or workflow change is needed to describe an accepted six-origin artifact honestly.

## Operation and containment

The workflow triggers only on a push to the exact dedicated publisher branch, with additional repository, event and ref job guards. Checkout and receipt-upload action revisions are pinned; checkout uses the triggering commit, a small sparse source set and no persisted credentials. There is no pull-request or manual-dispatch entry point.

The token has repository contents-write and actions-read permission. The narrower operation is enforced by the reviewed code and concrete-source review: the repository, publisher branch, destination reviews branch and owned directory prefix are constants. The ZIP filename is derived only from strict positive integer run/attempt/artifact IDs. Neither main nor the proof branch is a permitted destination.

The manifest rejects duplicate or extra fields, non-finite values, booleans substituted for IDs, malformed hashes, foreign repositories/refs, wrong paths, oversize archives and an unbound publication flag. The actual unbound CLI fails before creating its work directory or entering the API path. The helper checks its own and the workflow's bytes against the manifest.

Before the first write it checks the exact reviews parent, absence of the destination, original artifact/run/attempt/proof/workflow/repository metadata, successful source-workflow conclusion, canonical download endpoint, exact original ZIP size/SHA-256, expected member names, member restrictions and complete CRC validation. The original ZIP is neither repackaged nor extracted; its compressed inner TAR is never executed.

Authentication and provider redirects are delegated to the standard gh client. The helper fixes its API host and repository, supplies the token through the environment, removes listed debugging/trace switches and suppresses raw HTTP errors, request bodies and signed locations. I do not describe the helper as implementing its own redirect policy. Downloads are streamed to local files and size-checked afterward; the reviewed code does not claim a custom pre-completion HTTP-body limit.

## Exact tree and ref guarantees

The created blob ID must equal the locally computed Git object ID of the original ZIP. A complete raw remote-blob readback must reproduce its size and SHA-256.

The helper creates a tree from the exact reviewed parent with one explicit new ordinary file. Its independent old/new nonrecursive tree walk checks every sibling name, mode, type and object ID along the entire destination path; it rejects truncated trees and any overwrite. This verifies the sole-file delta without relying on a capped compare endpoint.

The commit is fetched back and checked for the exact tree and sole expected parent. A further ref read precedes a fixed-target update with literal `force:false`; the resulting ref is read back. Observed races abort, no write is retried, and the helper neither rebases nor forces a competing change. This is correctly described as a guarded non-force fast-forward operation, not an atomic API compare-and-swap. An uncertain network outcome requires readback of the recorded immutable objects; the helper does not attempt rollback or a repeated mutation.

## Independent verification and remaining binding

I reran all 31 existing network-free fixtures in a separate temporary copy after reading the harness. The generated report matched the author's report byte-for-byte at SHA-256 `f4efdb6d24dfb87513ca1fae5d8a2a0436812065f61a2c0699eb2efe9c0bf901`. These include wrong repository/ref/context, strict JSON/type failures, CRC failure despite a recomputed full ZIP digest, sibling-tree changes, existing destination, and races before the first write and before ref update. The transaction uses an in-memory fake; these checks perform no real API calls or writes and establish no hosted publication success.

For root's proposed first preservation, fresh read-only provider observations match the already accepted six-origin evidence: proof `576933834715f3dc39a792706dbe82c019bd8ff1`, run `48505660148`, attempt 1, artifact `16384824343`, 22,533,847 bytes, SHA-256 `514586ddf327bafed0c508dbd95312d2c2e0b1b204633a910921ef77eba095e0`. The run is successful and the artifact unexpired. I observed the destination reviews ref at `0fd33147b4c0060eb796b1dbf5f6c143a1916873`, tree `725bd0e7683e321ef3ad2c0776d53f348a387731`. These are candidate bindings, not a substitute for reviewing the final manifest and trigger commit.

The manifest's accepted-readback hash is a human-verified provenance association. The helper checks its syntax and records it; it does not inspect that record or perform theorem acceptance. Every publication receipt and terminal summary explicitly keeps `proof_acceptance:false`. Saving the accepted six-origin archive makes no claim about the still-pending seventh implementation or expanded Audit.
