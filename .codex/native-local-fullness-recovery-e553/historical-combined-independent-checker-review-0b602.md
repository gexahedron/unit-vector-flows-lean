# Combined independent review of the reconstructed acceptance checker

This document assembles independent source reviews after the executor restart and the subsequent correction of a historical-run binding assumption. It preserves the exact original reviews, implementation rationale and code diff below. The reconstructed checker and provider helper are new reviewed implementations; they are not represented as the lost predecessor's original bytes.

## Current reviewed implementation identities

| Implementation | Exact SHA256 | Independent review |
| --- | --- | --- |
| `accept_native_local_fullness_hosted.py` | `a46a0bd6f8a68d3db62efb9c554ecf1f9e30bf46333c3f681dedb2e71effef0f` | `/root/frontier_review`; unchanged core |
| `recovery_provider_archive.py` | `2f149fca21fa741591a2790c17d2e13ceda47848206e05b0eea95723a06809c8` | `/root/build_setup`; original general review plus the exact-diff supplemental review |

The current provider helper supersedes the earlier reviewed implementation `15e8ab9d688f45ab380c547728d75927b6359540d64b7b68bcb6d224acccffc9`. The previous combined review, SHA256 `85bf6cb2b88cc3a8ab0ecbed753468d16c03a2536731c97480d3d4b5a6c3357e`, is preserved byte for byte as `checker-review-history/combined-independent-checker-review-85bf6cb2b88c.md`. The previous helper is also preserved as `provider-binding-before-live-pr-correction.py`. The original core review's statements about the older helper and its then-pending complementary review are retained as historical text, not current implementation identities.

## Why the provider binding changed

Genuine retrieved GitHub records showed that a historical run's nested pull-request head follows the current PR head after peers advance the branch. Its top-level `head_sha`, `head_commit.id`, artifact producer head and raw runtime-merge parents retain the historical execution identities. The earlier helper incorrectly required the mutable nested head to equal the historical head. No provider response was edited to conceal that mismatch.

The corrected helper retains all immutable run, artifact, authenticated helper-source and runtime-head checks. It independently pins the original workflow base `e18f88e6150a6571de970f157c3f5c55c36e404b` and requires both exact ordered runtime parents. Nested PR head/base fields remain required, well-formed observations, explicitly recorded as observations rather than historical execution pins. The rationale, exact diff and complementary independent review below record the genuine provider evidence and a regression check using the actual successful historical baseline.

The core is unchanged. No strict Lean, source/configuration, recursive replay, bounded retry, owned-output or actual-origin axiom gate is changed. Provider/archive authentication alone does not accept a mathematical proof. At this revision of the combined source-review record, genuine independent acceptance of the ten-root run 9 remains pending.

## Provenance of the exact embedded records

| Record | Exact SHA256 | Role |
| --- | --- | --- |
| `reconstructed-core-independent-review.md` | `4ef230b3f029afd6fe9bd7999dbf766968057fc375c13db27bc2d62c28173550` | Current unchanged core review; earlier helper references are historical |
| `provider-archive-independent-review.md` | `f74c6084747b342bcf059381dc17c34d0eff0b03db4e720a2fb8bd045be6bf27` | Historical general review of the preserved 15e8 helper |
| `provider-live-pr-binding-correction.md` | `f6670972de02e30dff627db617b98d0d4bd61ba3f6414455f08aeff9fe1360a5` | Author's implementation rationale; not independent approval |
| `provider-live-pr-binding-correction.diff` | `6846fa7e30cfb69b54ef5aa3916a6276f1caa907a076e9b9aee509a854b3beba` | Exact change from the preserved 15e8 helper to current 2f149 helper |
| `provider-mutable-pr-binding-review.md` | `7ce1b08dca455c81cbe607e57a736c3df03b31b998c69f637a065cbb917f5d10` | Complementary independent review superseding the old binding assumption |

Content between each BEGIN/END marker pair is the corresponding original file byte for byte. Assembly adds only this cover, separators, markers and a display fence around the diff. Publication must retain the exact two current implementation files alongside this review and the genuine independent acceptance receipt. This source-review record grants no proof or metadata status.

---

<!-- BEGIN exact reconstructed-core-independent-review.md; SHA256 4ef230b3f029afd6fe9bd7999dbf766968057fc375c13db27bc2d62c28173550 -->
# Independent review of the reconstructed local-fullness verifier

Reviewer: `/root/frontier_review`. This records a source review after the executor
reset, not an execution of acceptance and not recovery of the previous verifier
byte for byte.

## Reviewed identities

- Reconstructed core: `accept_native_local_fullness_hosted.py`, SHA-256
  `a46a0bd6f8a68d3db62efb9c554ecf1f9e30bf46333c3f681dedb2e71effef0f`.
- Lost predecessor, independently reviewed before the reset: SHA-256
  `134e544c4ff4d5fa3e2c1aaa7dd24e36555319bed97b8817127e55e59c2678df`.
- Separate provider/archive helper authored by this reviewer, awaiting the
  complementary review by `/root/build_setup`: SHA-256
  `15e8ab9d688f45ab380c547728d75927b6359540d64b7b68bcb6d224acccffc9`.

The core and helper both parse as Python. No acceptance invocation was performed
for this review. Failed hosted runs remain diagnostic evidence only.

## Findings

No concrete missing acceptance gate was found in the reconstructed core at the
reviewed hash. The following controls were checked against the exact recovered
CI helper sources and the retained predecessor review requirements.

1. **Executed verifier and helper bytes.** The command requires explicit reviewed
   SHA-256 values for both files. The provider helper is executed from the exact
   checked source bytes rather than a potentially stale bytecode file. Both
   source files are reread before any accepted output is written.
2. **Immutable source and configuration.** Git objects are resolved by full
   commit identity and blob SHA-1 is independently recomputed. The exact owned
   source/configuration inventory is reconciled with the frozen helper, exported
   archive, immutable proof tree, current Git tree, and current regular files.
   Every reachable project source is checked the same way, including its import
   header; source/configuration bytes and current HEAD are rechecked at the end.
3. **Fixed helper and API inventory.** Eleven unchanged helper/workflow hashes
   are fixed in the core. `expected-sources.json` is bound to the explicit
   immutable CI commit, exported bytes, and exact 10-root/9-owner/28-head
   inventory digest. The audit requires 25 theorem heads and three definitions.
4. **Compiler and external foundation.** The compiler binary and release archive
   digests, exact package revisions and repositories, bootstrap identity,
   command-log digests, stable source/configuration snapshots, and six-part
   external artifact inventory are reconciled. The report explicitly states
   that external proof binaries are an inherited foundation; it does not claim
   independent local recompilation or rehashing of unavailable external bytes.
5. **Complete project dependency graph.** The closure is recomputed from actual
   project import headers, checked for cycles and unresolved nonbuiltin imports,
   and required to contain exactly the target-reachable graph. Every project
   receipt has a successful direct compiler invocation, stable before/after
   source/configuration/direct-import artifact fingerprints, six output-part
   hashes, the exact command recipe, and a matching compiler log. Indirect peer
   verification receipts are rejected.
6. **Changed-source replay.** Changed project sources are recomputed from the
   immutable original baseline. The entire descendant set is determined from
   the import graph. Recursive certificates are recomputed from complete source
   DAGs, compiler, root and package configurations, options, and dependency
   digests. Every affected receipt and the collector's replay inventory must
   match these values. Same-run invocation and replay times must lie within the
   candidate interval. Historical receipts are not falsely described as fresh
   invocations of the current run.
7. **Bounded memory retry.** Only authenticated pure functions are extracted
   from the frozen build helper. The preserved policy admits one exact memory
   exception and one memory-only increase for an eligible non-owned dependency,
   with stable inputs, configuration, compiler, environment, producer identity,
   timing, isolation, and preserved failure receipt/log bytes. Owned strict
   roots cannot acquire acceptance through this exception. A pending or failed
   retry ledger rejects the candidate.
8. **Ten fresh strict roots and sixty outputs.** All owned targets must have
   successful strict receipts from this exact run, exact candidate receipt
   digests, and recomputed recursive certificates. All sixty exported compiler
   output parts are rehashed and their exact file set is checked. Queue status
   must report the complete target and affected-source inventories with no
   pending or running work.
9. **Actual-origin axiom audit.** The frozen pure audit parser checks every
   reported actual-origin declaration, including private/generated declarations,
   against the permitted recursive axioms, exact exported names/kinds/owners,
   and per-origin summaries. Its result must agree with the standalone summary
   and candidate audit payload, both bound to the successful strict audit log.
10. **Publication boundary.** The separate provider/ZIP authenticator is called
    before content validation. The core then binds its open archive descriptor
    to the authenticated file identity. Archive bytes, provider inputs, and
    verifier sources are rechecked before extraction or output. Existing
    acceptance/report destinations are refused. No successful report is written
    before these gates finish.

## Trust boundary retained

The owned sixty output parts are exported and rehashed. Non-owned project
binaries are represented by their original compiler receipts and recursively
reconciled artifact hashes; their unavailable binary bytes are not asserted to
have been locally rehashed. Official pinned external caches are likewise an
explicit inherited foundation. This matches the stated predecessor boundary
and does not turn a workflow conclusion into a proof check by itself.

The provider/archive helper is my authored contribution, so this document does
not claim independent review of that file. Its complementary review must be
recorded before executing the reconstructed acceptance path.
<!-- END exact reconstructed-core-independent-review.md -->

---

<!-- BEGIN exact provider-archive-independent-review.md; SHA256 f74c6084747b342bcf059381dc17c34d0eff0b03db4e720a2fb8bd045be6bf27 -->
# Independent review of the reconstructed provider/archive helper

Reviewer: build_setup. Author of the reviewed helper: frontier_review.

Reviewed file: recovery_provider_archive.py.
Reviewed SHA256: 15e8ab9d688f45ab380c547728d75927b6359540d64b7b68bcb6d224acccffc9.

This is a new recovery implementation after the executor erased /tmp. It is
not represented as the lost verifier's original bytes. This helper produces
provider/ZIP provenance only and never grants mathematical acceptance.

## Source review

The helper requires raw independently retrieved GitHub provider objects. It
binds repository identity, validation-only PR31 and both fixed branch names,
workflow path, the caller's full immutable reviewed helper commit, successful
run/attempt, artifact identity/name/run/head/repository, size and SHA256, and the
raw runtime merge commit with the exact ordered PR base/head parents. Candidate
timestamps must lie inside the provider run interval.

Archive paths are canonical relative file paths, with no traversal, control
characters, duplicates, encrypted members, directory members, or symlinks or
special files. The archive must contain a complete strict-check candidate.
Every manifest entry is rehashed and size-checked, and the manifest must cover
the exact exported file set. No archive member is executed or extracted here.

Regular-file reads bind device/inode/size/mtime/ctime and forbid final-component
symlinks. The public integration guards bind the core's open archive descriptor
to the previously hashed archive and rehash the archive and raw provider inputs
before the core writes any result. The returned dictionary contains identity
and provenance fields, without replacing the core's status or schema.

The helper remains a provider-input trust boundary: the caller must retrieve
the raw metadata through the authenticated GitHub connector, as done in this
session. It does not purport to add a provider signature to arbitrary JSON.

## Concrete verification

The actual previously accepted baseline's original ZIP was retrieved again from
GitHub, and its provider metadata was checked by this helper:

- Run: 47699278293; artifact: 16008437982.
- CI head: f40f862152345b5abffcea9461a48cdb740fb6cd.
- Runtime merge: f652834683b7ecc51f3621c99a76f655e8d76291.
- ZIP bytes: 24644146.
- ZIP SHA256: 857b5f2e07c086114173bbd6458ad12a726b9323ded00191f2d52aa77e045b2c.
- All 8117 manifested files authenticated.
- Open-descriptor identity and final archive/provider-input rehash guards passed.

This was a positive test of provider/archive authentication only. It did not
emit a new full proof acceptance report and does not validate the later
ten-root extension.

The actual failed run8 (47704159865, artifact16011633190) was rejected at
the required successful-provider-run gate. Its authenticated diagnostic archive
remains separate from any successful candidate.

The helper source remained byte-identical to the reviewed SHA throughout these
checks. No acceptance gate defect was found in the reviewed implementation.
<!-- END exact provider-archive-independent-review.md -->

---

<!-- BEGIN exact provider-live-pr-binding-correction.md; SHA256 f6670972de02e30dff627db617b98d0d4bd61ba3f6414455f08aeff9fe1360a5 -->
# Correcting the historical-run binding of mutable PR metadata

This is the implementation rationale for the parent-authorized correction to
`recovery_provider_archive.py`. It is not its author's independent approval and
does not assert that a run or archive has passed acceptance.

## Observed provider behavior

Genuine GitHub run responses distinguish the run's fixed top-level commit from
the currently linked pull request. After a peer advanced PR31, run 9 still
reported top-level `head_sha` and `head_commit.id` equal to
`908bfaeae78dd122ae836e096b89945b0b72618b`, but its nested PR31 head became
`af3d97e4ba0cfb33b644c299e1e1f380fc87054a`. The attempt-1 endpoint gave the
same observation. A fresh response for the older failed run 7 likewise kept
its top-level `6a3b0485e9666f9e8405ddab842d97bdb3cdaf26` while its nested
PR head became `af3d97e4ba0cfb33b644c299e1e1f380fc87054a`.

Thus equating a historical run's head with the nested PR's current head was an
incorrect provider-schema assumption. Updating or fabricating a saved provider
response would conceal this error; no provider JSON was edited.

The original verification base is independently retained as
`e18f88e6150a6571de970f157c3f5c55c36e404b`. Genuine run-5 metadata and the
historical run-8 response captured before the peer export contain that base.
The genuine raw runtime-merge record for run 8 has exactly the parents
`[e18f88e6150a6571de970f157c3f5c55c36e404b,
ad70b3fb76811ce3829b9f6bf74eca86b53d5ed0]`.

## Narrow code correction

The old reviewed helper is preserved byte for byte as
`provider-binding-before-live-pr-correction.py`, SHA-256
`15e8ab9d688f45ab380c547728d75927b6359540d64b7b68bcb6d224acccffc9`.
The corrected helper has SHA-256
`2f149fca21fa741591a2790c17d2e13ceda47848206e05b0eea95723a06809c8`.
The exact diff is saved as `provider-live-pr-binding-correction.diff`.

The correction does the following:

1. Keeps the explicit expected immutable helper commit equal to the run's
   top-level `head_sha`, its `head_commit.id`, and the artifact's own workflow
   head. The core still checks frozen helper bytes against that immutable Git
   commit. None of these historical identities is replaced by the current PR.
2. Continues to require PR31, the exact repository IDs and URLs, and the exact
   head/base branch refs. Both nested SHA fields must be well-formed full commit
   identities, but are recorded as observations of the linked PR rather than
   authorities for historical execution.
3. Pins the independently reviewed original base directly. The authenticated
   raw runtime merge must still have exactly two ordered parents: the original
   base and the explicit historical helper head. It no longer derives a
   historical base assertion from a mutable nested PR object.
4. Adds `workflowBaseSha` and `providerPullRequestObservation` to the receipt.
   The latter preserves both observed nested SHAs and explicitly states that
   they are not historical commit bindings. The complete raw input file hashes
   remain recorded and rechecked without modification.

The successful run/attempt requirements, exact run/artifact IDs, repository and
workflow identity, archive size/digest/expiry, runtime-commit identity, complete
candidate, ZIP path checks, exact manifest file set and every file digest,
candidate time interval, and final file-identity/byte guards are unchanged.

The independent checker core remains byte-identical at
`a46a0bd6f8a68d3db62efb9c554ecf1f9e30bf46333c3f681dedb2e71effef0f`.
Its Lean source/configuration, recursive receipt/replay, strict compilation,
bounded retry, sixty owned output parts, and actual-origin axiom gates are
unchanged. No CLI change or current-PR fallback was introduced.

## Preserved genuine evidence

Paths below are relative to `recovery-support/`.

| Record | SHA-256 |
|---|---|
| `provider/run9-after-peer-head-provider.json` | `d87da690047317b83ce31afa5f3653f670331908563f91df8fea74fcc61cb49b` |
| `provider/run9-attempt1-after-peer-head-provider.json` | `8db9b5c2866108b3d7d8dcf79960372340c46fa73d102f393b2e5e2e125632ef` |
| `provider/run7-after-peer-head-provider.json` | `6581befeedefd871d7bedf05b2d83d758876d649c23b6fc4ae8bc6f8ce261d68` |
| `provider/run-47699278293-provider.json` | `7063573a138f22deb7368066219f68aeef4eaefd2587192b7db86c807410bfdc` |
| `historical-run8-provider-before-peer-export.json` | `f8449ce21537a138433fa24e9f0262c9cd6bb0259282296372b8737be2ae8dc5` |
| `provider/workflow-f7930db1981c-provider.json` | `fdccb2bfb7887c3a319098ec2323740ac80cc717b0656bc50ca19179d5bc8e7f` |

As complementary provenance, genuine raw Git commit records show the chain
`908bfae... → e90bba1... → af3d97e...`, adding and then removing the peer's
export workflow. The original and current commits both have tree
`dd0ab880c08d7e914ec4bd6bcca826920a77b64e`, so the advancement ultimately
preserved all CI file bytes. This observation is useful context, not a
substitute for the immutable run/artifact/merge checks.

At implementation review time run 9 was still active and its final artifact
and raw runtime merge were not yet available. No runtime SHA was invented,
no failed run was converted into successful evidence, and no acceptance was
invoked. Complementary independent review and a new exact helper hash are
required before the corrected helper may be used for acceptance.
<!-- END exact provider-live-pr-binding-correction.md -->

---

```diff
<!-- BEGIN exact provider-live-pr-binding-correction.diff; SHA256 6846fa7e30cfb69b54ef5aa3916a6276f1caa907a076e9b9aee509a854b3beba -->
--- reviewed-before-15e8ab9d.py
+++ reviewed-after-2f149fca.py
@@ -23,6 +23,9 @@
 PULL_REQUEST = 31
 HEAD_BRANCH = "codex/native-local-fullness-verification-20261206-e553"
 BASE_BRANCH = "codex/base-conservation-verification-20261206-33b22"
+# Independently reviewed original verification base, present in genuine saved
+# run metadata and raw runtime-merge parents. A live PR payload is not its pin.
+WORKFLOW_BASE_COMMIT = "e18f88e6150a6571de970f157c3f5c55c36e404b"
 WORKFLOW_PATH = ".github/workflows/native-local-fullness-validation.yml"
 API = "https://api.github.com/repos/" + REPOSITORY
 WEB = "https://github.com/" + REPOSITORY
@@ -232,13 +235,17 @@
     require(isinstance(pulls, list) and len(pulls) == 1, "Run must identify exactly the reviewed PR")
     pull = pulls[0]
     require(pull.get("number") == PULL_REQUEST and pull.get("url") == API + "/pulls/31" and
-            pull.get("head", {}).get("sha") == head_sha and
-            pull["head"].get("ref") == HEAD_BRANCH and pull.get("base", {}).get("ref") == BASE_BRANCH,
+            pull.get("head", {}).get("ref") == HEAD_BRANCH and pull.get("base", {}).get("ref") == BASE_BRANCH,
             "Run PR identity differs")
     _repository(pull["head"].get("repo"))
     _repository(pull["base"].get("repo"))
-    base_sha = pull["base"].get("sha")
-    require(_sha(base_sha, 40), "Run PR base commit is not immutable")
+    # GitHub's nested PR object follows the current PR even in old run/attempt
+    # responses. Preserve it as an observation; historical execution is bound
+    # by the immutable run head, head_commit, artifact head and merge parents.
+    observed_pr_head = pull["head"].get("sha")
+    observed_pr_base = pull["base"].get("sha")
+    require(_sha(observed_pr_head, 40) and _sha(observed_pr_base, 40),
+            "Invalid observed PR head/base SHA")
     started, completed = _timestamp(run["run_started_at"]), _timestamp(run["updated_at"])
     require(started <= completed, "Provider run interval is reversed")
     require(type(artifact.get("id")) is int and artifact["id"] == artifact_id and
@@ -270,8 +277,8 @@
             "Raw runtime merge-commit identity differs")
     parents = commit.get("parents")
     require(isinstance(parents, list) and len(parents) == 2 and
-            [parent.get("sha") for parent in parents] == [base_sha, head_sha],
-            "Runtime merge does not have the exact PR base and reviewed CI head as parents")
+            [parent.get("sha") for parent in parents] == [WORKFLOW_BASE_COMMIT, head_sha],
+            "Runtime merge does not have the pinned original base and reviewed CI head as parents")
     for parent in parents:
         require(parent.get("url") in {API + "/commits/" + parent["sha"], API + "/git/commits/" + parent["sha"]},
                 "Runtime merge parent repository differs")
@@ -289,6 +296,7 @@
         "artifactBytes": archive_identity["bytes"],
         "artifactIdentity": archive_identity,
         "workflowHeadSha": head_sha,
+        "workflowBaseSha": WORKFLOW_BASE_COMMIT,
         "workflowMergeSha": runtime,
         "workflowPath": WORKFLOW_PATH,
         "repository": REPOSITORY,
@@ -296,6 +304,15 @@
         "pullRequest": PULL_REQUEST,
         "providerRunUrl": run["html_url"],
         "providerArtifactUrl": artifact["url"],
+        "providerPullRequestObservation": {
+            "number": PULL_REQUEST,
+            "headRef": HEAD_BRANCH,
+            "headSha": observed_pr_head,
+            "baseRef": BASE_BRANCH,
+            "baseSha": observed_pr_base,
+            "usedAsHistoricalCommitBinding": False,
+            "reason": "Nested PR metadata is mutable; historical identity uses the exact run head, head_commit, artifact head, authenticated helper commit, and both pinned runtime merge parents.",
+        },
         "providerInputSha256": {key: sha256(value) for key, value in raw.items()},
         "providerInputIdentity": identities,
         "providerInputPaths": {key: str(path.absolute()) for key, path in inputs.items()},
<!-- END exact provider-live-pr-binding-correction.diff -->
```

---

<!-- BEGIN exact provider-mutable-pr-binding-review.md; SHA256 7ce1b08dca455c81cbe607e57a736c3df03b31b998c69f637a065cbb917f5d10 -->
# Independent review of the mutable PR metadata correction

Reviewer: build_setup. Author of the correction: frontier_review.
Reviewed helper SHA256: 2f149fca21fa741591a2790c17d2e13ceda47848206e05b0eea95723a06809c8.
Core verifier remains unchanged at a46a0bd6f8a68d3db62efb9c554ecf1f9e30bf46333c3f681dedb2e71effef0f.

## Observed defect

Genuine newly retrieved GitHub run9 and old completed run7 records preserve their
historical top-level head_sha and head_commit.id, but their nested pull_requests
head.sha follows the current PR head. The attempt-specific run9 endpoint does
the same. Those raw responses were saved without semantic edits.

Run9 observation:
provider/run9-after-peer-head-provider.json
SHA256 d87da690047317b83ce31afa5f3653f670331908563f91df8fea74fcc61cb49b.

Old run7 observation:
provider/run7-after-peer-head-provider.json
SHA256 6581befeedefd871d7bedf05b2d83d758876d649c23b6fc4ae8bc6f8ce261d68.

The peer advanced PR31 through a temporary cache-export workflow addition and
removal. Authenticated immutable commit records show the original CI commit908b
and current af3d have the same tree dd0ab880c08d7e914ec4bd6bcca826920a77b64e.
No frozen hosted helper or mathematical source is changed by this correction.

## Replacement binding

The helper now pins original workflow base
e18f88e6150a6571de970f157c3f5c55c36e404b independently of the mutable nested PR.
That exact base is present in the genuine preserved run5 and run8 records and
their raw runtime merge-commit parents.

Historical run5 provider record:
provider/run-47699278293-provider.json
SHA256 7063573a138f22deb7368066219f68aeef4eaefd2587192b7db86c807410bfdc.

Historical run8 runtime merge provider record:
provider/workflow-f7930db1981c-provider.json
SHA256 fdccb2bfb7887c3a319098ec2323740ac80cc717b0656bc50ca19179d5bc8e7f.
Its ordered parents are the independently pinned base and original ad70 CI head.

The exact historical CI head remains required in the top-level run head,
head_commit, artifact producer head, authenticated immutable helper source, and
second runtime merge parent. The first runtime merge parent must equal the
independently pinned original base. The stable PR31/repository/branch/workflow
association checks remain required.

The nested PR head/base must still be well-formed full SHA values and are
preserved explicitly in providerPullRequestObservation, labelled as current
observations rather than historical execution pins. Raw provider bytes remain
unchanged and hashed in the resulting provenance.

## Concrete regression check

The original successful baseline ZIP and artifact/runtime metadata were checked
against a genuinely newly retrieved run5 response whose linked PR head is af3d,
while its immutable historical workflow head remains f40f862152345b5abffcea9461a48cdb740fb6cd.
The corrected helper authenticated all8117 manifested files and the exact
immutable runtime parents. Open-descriptor and final byte-identity guards passed.

Newly retrieved run5 raw metadata SHA256:
cb7ea759c536b2beeafaf4c3ed9e37f83a2602c4d340d86ac03a9daa0e0c47b8.

This was provider/archive authentication only. It emitted no mathematical
acceptance report and grants no status to the later ten-root candidate.

The independent diff review found only the described replacement binding and
explicit observation/provenance fields. No strict Lean, source, configuration,
recursive replay, bounded retry, owned-output or axiom-audit gate was changed.
<!-- END exact provider-mutable-pr-binding-review.md -->

---

