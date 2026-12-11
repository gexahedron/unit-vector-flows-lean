# Independent hosted controller review

**Verdict: accepted for the scoped launch; no blocking issue found.** This reviews controller source and its recorded producer API evidence. It does not certify a hosted compilation, emitted axiom audit, or mathematical acceptance.

Reviewer: `/root/paper_contract`.

Reviewed controller: `/home/agent/jain-a822/hosted/continuation-jets-application-check-a822.yml`.

Exact controller SHA256: `53d80a5909c340e78e4502da6072cc50e96fcae1af8af794c4b4568cb0e661d7`.

Exact proof commit: `f7a5042f886387b56f6c3574d0072e1dee2bdaba`.

## Scope and unchanged proof inputs

The controller checks out the exact proof commit and independently checks the contribution manifest against a literal list of 12 implementation modules plus `ApplicationAudit`. The checks require 13 distinct owned roots, the expected action, and exactly the intended audit root. I reproduced the unchanged common checker's plan locally: its source commit matches, the changed-path list is empty, the scope is not whole-project, and the roots are exactly those 13 modules.

The old core contribution is explicitly treated as a dependency. Its manifest, 11 implementation modules, and one audit module match commit `4848456843782382b90792591314deb333c6749e` byte-for-byte, and none overlaps the application-owned list. I independently checked these bindings against the Git objects. All 13 application-owned sources also still match the earlier independent source reviews.

The source provenance binds all tracked input files before and after the run. It records both the proof commit and controller/workflow commits, preserves the owned sources and relevant configuration/helper files, and fails if tracked inputs change. The workflow itself requests only `contents: read` and `actions: read`, disables persisted checkout credentials, and contains no proof-source edit or repository publication step.

## Trusted checker and fresh ownership boundary

The controller verifies the exact unchanged helper hashes:

| File | SHA256 |
| --- | --- |
| `tools/lean/ci.py` | `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be` |
| `tools/lean/lean_gate.py` | `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e` |

The build command uses this checker's ordinary Lake dependency validation, `--jobs 1`, and `--fresh`. The checker's private strict namespace excludes every owned module's existing outputs before fresh elaboration. The controller does not replace dependency tracing, alter proof options, or change the checker to bypass a failed import. Its resource selection is recorded in provenance.

## Authenticated checkpoint restoration

The saved producer API snapshots independently confirm the controller's checks for:

| Field | Verified value |
| --- | --- |
| Repository | `gexahedron/unit-vector-flows-lean` |
| Producer run | `48297215790`, attempt 1, completed successfully |
| Producer workflow | `.github/workflows/continuation-smooth-recovery-bfe9.yml` |
| Producer controller commit | `c427c3fa47fab76cd29325efb37f8cfe42a77939` |
| Artifact | `16282965721`, `lean-checkpoint-1`, not expired in the saved response |
| Artifact size | 3,625,173,258 bytes |
| Checkpoint ZIP digest | `612b5f64dd60ace4b12f75cd2fda862e31313c4cb16ec55c40c6d0e505998943` |

The artifact's run, branch, controller commit, repository, and source repository IDs all agree with the producer snapshot. This is the large reusable checkpoint artifact; it is distinct from the smaller proof-evidence ZIP with digest `5a08fa4a…` reviewed earlier.

At runtime, the controller downloads authenticated API metadata and the pinned artifact, streams the archive to disk, recomputes its digest, and limits the outer ZIP to the two exact expected regular members. It then verifies the checkpoint's declared producer and proof commit `84a38cf7e411084a7c2b0c036bb61591786d3087` before invoking the unchanged `ci.py restore` path. That trusted restore verifies the inner archive checksum, compatible compiler/platform/configuration identity, complete file inventory, individual file digests, permissible paths, absence of links, and conflicting destinations before installing cache entries.

Using the documented manual restore path is appropriate here: the ordinary `ci.py fetch` intentionally allows only the standard `lean-ci.yml` producer, while this controller expressly pins and authenticates a different reviewed scoped producer. The common fetch/restore/checker implementation is unchanged.

The subsequent package step verifies every locked package's actual Git revision and tracked source cleanliness, verifies unchanged project configuration, and records the actual compiler digest. Scoped cache hits retain the explicit compatible cache key and remain dependency progress; they do not supply acceptance for the owned roots.

## Failure evidence

Normal step failures still reach source revalidation and the evidence collector through `always()`. The collector keeps proof-bound plans, summaries, logs, receipts, and owned facets. Restored runs from a different proof commit are excluded from the application evidence. Existing incremental outputs are placed in explicitly named partial-output directories and are not represented as strict receipts. Such files may predate a failed attempt and must be assessed as diagnostic progress; acceptance must use the fresh strict results and their input bindings.

The evidence inventory says that partial compiler output provides no automatic mathematical acceptance. Compatible cache/checkpoint preservation is likewise labeled progress. Source-bound diagnostics are uploaded before checkpoint packaging, so a later packaging failure does not invalidate an already uploaded diagnostic artifact.

`always()` is not a guarantee against job-level timeout, runner loss, cancellation, or artifact-service failure. The controller does not claim that guarantee. Fresh successful results still require review of the exhaustive emitted audit and the original mathematical contract.

## Independent checks and review boundary

I independently parsed the YAML, syntax-checked all 12 shell blocks and all 9 Python blocks, reproduced the exact owned plan, checked all owned source-review bindings, checked the old-core Git-object bindings, and verified every pinned API field against the saved snapshots. The paired JSON contains the exact source, helper, producer-snapshot, and prior-review hashes.

No proof source or common build helper was changed by this review. A launch is justified for these controller bytes and this proof commit. Any new source commit or controller change requires refreshed bindings; successful compiler and audit evidence remains the next gate.
