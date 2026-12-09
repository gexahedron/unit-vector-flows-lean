# Independent concrete receiver and producer-pin review

Reviewer: `/root/paper_audit`  
Date: 2026-12-09  
Repository: `gexahedron/unit-vector-flows-lean`  
Scope: the concrete evidence receiver's immutable source, syntax and exact provider bindings

## Concrete immutable receiver

- Draft commit: `6cdbd3dd6992dd21b217d78896778398346c7d36`.
- Draft tree: `3d76f87f2a731ca17a82cf5f7a19a69a678851c3`.
- Parent controller: `2a78f33cd8390049050510e39cf2f87b0e08fb75`.
- Workflow path: `.github/workflows/native-limit-evidence-review-ba51.yml`.
- Workflow Git blob: `400a91ecfb0920bb41076b30e99a6a6e2b201b43`.
- Workflow SHA-256, independently recomputed on the reconnected host: `a9769760b044db66763995fdb5cd3d826888ff2e86ace42f7dab4e8910db1f8c`.
- Checker Git blob: `79717635a650a9ec9347be5f6e57d5c3c415975e`.
- Checker SHA-256, independently recomputed: `1d0ef3fb1599242c63b546428b22fd6e2cca79a23150317a3c7f112645d80524`.

I independently fetched the draft Git commit, workflow and checker. The tree and parent match the values above. Exact full-content comparison shows that the concrete workflow is the previously independently reviewed v2 template with only its seven intended placeholders substituted. The checker is byte-identical to the already reviewed version.

The v2 source review remains applicable: immutable Git blob [7571957fb29ce5ab680428a706f349d7965c76e5](https://api.github.com/repos/gexahedron/unit-vector-flows-lean/git/blobs/7571957fb29ce5ab680428a706f349d7965c76e5).

## Independently checked concrete pins

| Field | Verified value |
|---|---|
| Proof commit | `48d2cf79ff4e0394e1ade73797eb36e80d83b733` |
| Proof tree | `7b4ba263b3477a6b1f098ba7d4bd63df01865c9e` |
| Primary controller | `2a78f33cd8390049050510e39cf2f87b0e08fb75` |
| Primary run | `48268937741`, attempt 1 |
| Primary job | `148181437046` |
| Original provider artifact | `16267725597` |
| Artifact name | `native-limit-verification-ba51-48268937741-1` |
| Provider ZIP SHA-256 | `54c7799ef6e0c1cafc9e3de2f7f5e24c9bf4f577741c41f22d226fda3c245b64` |
| Provider ZIP size | 9,149,602 bytes |

The proof/tree identity was already independently read from the proof Git commit. The exact primary controller workflow, Git blob `29af2c2b08dd2ce27d902114aa570cf037244d32`, independently confirms its proof pin.

Fresh GitHub provider records independently establish:

- The primary run's head SHA is the pinned controller, its branch is `codex/native-limit-verify-20261209-ba51`, its workflow path is `.github/workflows/native-limit-diagnostic-ba51.yml`, and its trigger event is `push`.
- The selected job is returned in that exact run's job collection and has the pinned ID.
- The four required steps all have successful conclusions: source/scope binding; exact dependency build plus fresh whole-contribution elaboration; unchanged-proof-input verification; and source-bound diagnostic/fresh-output upload.
- The selected artifact is returned for that exact run, has the exact pinned ID/name/size/digest, is unexpired, and its own workflow_run object binds it to the same run and controller head SHA.
- The artifact's 9,149,602-byte size is below the receiver's 64 MiB limit.

The first read observed an in-progress overall run despite completed build/upload steps. A subsequent fresh provider read confirms **completed / success**, attempt 1, with `updated_at = 2026-12-09T09:27:33Z`. The receiver's requirement that the producer be completed is therefore met in the final independently observed state. No early publication recommendation was made while that status was pending.

## Executed syntax and hash validation

After the workspace reconnection, I ran only a small read-only syntax/hash check on the fetched workflow and checker strings. It made no repository edits and launched no Lean compiler.

The check exited 0 and verified:

- YAML parsing succeeds.
- All four workflow shell blocks pass `bash -n`.
- All four embedded Python heredoc bodies pass Python AST parsing.
- The unchanged checker passes Python AST parsing.
- The workflow's recomputed SHA-256 equals the exact reviewed concrete hash above.
- The checker's recomputed SHA-256 equals the workflow's pinned checker hash.
- All environment pins parse as the intended concrete values; no placeholder remains.

## Review result and limits

The concrete bindings and source/syntax checks support publishing and running this exact receiver. The reviewed receiver remains read-only with respect to repository contents and Actions, and its only writes are local verification outputs and uploaded evidence. It does not merge or move a repository ref.

This review authenticates the provider metadata and the receiver that will independently check the untouched ZIP, all source bindings, all 29 fresh roots and exhaustive axiom evidence. It does not substitute metadata success for reading that evidence. The unchanged receiver checker must still run successfully against the pinned archive, and permanent artifact transfer must still be verified through its complete final inventory and global ZIP digest.

The parent separately reported a successful local run of that unchanged checker over the downloaded original provider archive and all 15,979 tracked source hashes, with 28 origins, 114 required public heads, 183 declarations and 61 private declarations and only the standard three recursive axioms. Those results are not relabelled as a second independent checker execution by this reviewer. The hosted receiver and the final exact mathematical-contract report provide the next explicit acceptance gates.

This review creates only an immutable report blob; it moves no refs and changes no proof, checker or workflow source.
