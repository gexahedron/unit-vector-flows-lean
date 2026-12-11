# Independent source review of the isolated artifact verifier

Reviewer: `/root/final_contract_review`, non-author of this verifier and of the Lean implementation. Date: 2026-12-09.

**Bounded verdict: source-level GO for the exact verifier recipe below.** Real successful-producer pins must be checked before its execution. This review runs no verifier, compiler, archived helper, Lean process or cache operation. It does not accept a producer artifact or the mathematical action.

## Exact source and scope

Final candidate: `458fa3e79a0b681196bc48ed058df600e952ceed`, tree `07b1fe03958863ed9ee709942d87da1c0ecaf8a4`.

Its sole parent is initial review draft `f99adcd81ea5e0a51191aa01de5712c0bdeec409`, tree `90512cfacf040eb2f324c93d355566cb49f30a9e`. That draft's sole parent is integration `36152f9966cc77f7e13be7c58d9f74af4312dcac`.

The complete delta from that integration consists of exactly three added files:

| File | Final Git blob | Independently calculated SHA256 |
| --- | --- | --- |
| `tools/lean/continuation_phase_artifact_verify_0b33.py` | `42b27a3d0c31becea369afaa6bc6ecf82f6dc08d` | `dd99344196adeabf827094f6520b4be2738eed1f38f2c75ed36dfa569ada1eba` |
| `.github/workflows/continuation-phase-artifact-verify-0b33.yml` | `57efdcfb03e2c69720e68847ee9495e54aed2d9e` | `6e06d3a3e274649d91bf0c0c4de60ab5fe9e496baf462a04c6155b98c0e7264c` |
| `blueprint/evidence/continuation-physical-phase-20261209-0b33/artifact-verification/README.md` | `f602a39cb6ceac5af94323a675271a1b0b81997a` | `4fbe6a4719488cc6ed8456846f93ea3ab6bf0e047af741dbcd06f483a8d8cea6` |

I fetched and read the complete initial helper, workflow and note, then fetched the complete final helper/note and compared the exact follow-up. Reconstructing the final helper by only the three agreed refinements reproduced its full bytes. The workflow did not change. There is no pins file and no execution result in this candidate.

The three refinements are narrow and appropriate:

1. Owner and overall `distinct_axioms` summaries are compared as duplicate-free sets, avoiding an unsupported assumption that Lean `Name.quickLt` and Python lexical ordering coincide. The fixed `allowed_axioms` array remains exact.
2. The source lexer retains the previously reviewed depth-only terminal check. Requiring its simplified string state to be closed would falsely reject some Lean character literals containing a quote.
3. The temporary bare Git view has one fixed named promisor origin. A reachable source omitted by the 2 MiB initial filter can be retrieved from that same origin, under the same credential/redirect restrictions, before its 8 MiB read bound and exact blob check.

No Lean source, original audit, contribution manifest, common gate, producer workflow or active primary/integration ref is modified. Only the isolated review branch has advanced.

## Producer and archive identity

The script requires an exact-schema regular pins file at its fixed owned path. Numeric IDs must be positive integers; commit/tree/workflow identities and SHA256 values have strict formats. The selected event must be push or workflow_dispatch.

Before reading evidence, it checks the actual GitHub run, attempt, successful job, repository, branch, source commit, workflow path and required successful steps. It checks the actual artifact ID, derived name, size, GitHub digest, expiration status and producing run/source. The producer's root tree is checked separately. A different verifier run and its actual GitHub event identity are retained separately; the producer environment is never impersonated.

The raw ZIP is downloaded from the original artifact endpoint, bounded and rehashed against both its pins and metadata. The exact three-member ZIP inventory is required. The inner tar digest and sidecar are checked; exterior and interior manifests must be byte-identical. The tar's exact inventory must equal the manifest plus manifest.json, and every included file is rehashed and size-checked. Noncanonical/traversing names, duplicate names or JSON keys, encryption, links, sparse/special members and excessive payload sizes fail closed. Archive contents are read into data structures; nothing is extracted for execution.

This is actual original-archive integrity verification, not a replacement synthetic producer packet. The recipe does not permanently republish the raw archive.

## Source, common receipts and outputs

The checker compares archived source bodies to the exact producer Git tree and Git blob identities. It checks the pinned four-parent composition, preservation of the pinned main, byte-exact predecessor namespace, initial primary composition and allowed owned descendants. Original audit/manifests/configuration are protected. The selected contribution must be exactly the 34 implementation owners and one integration audit; both contribution copies agree.

The original producer packer, workflow and integration-audit Git blobs are fixed. The common CI and gate content hashes were independently recalculated in this review:

- `tools/lean/ci.py`, blob `e54aab6a61d786c96d0ea94301f92240e4296ae5`: SHA256 `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be`.
- `tools/lean/lean_gate.py`, blob `6ca3bf0ddf9629f721a4c1c494534d33da641d4b`: SHA256 `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e`.

I read the actual common fresh-check/receipt code and original integration packer. The new verifier's requirements agree with their formats. In particular, it requires the exact current root-source hashes, matching source/event/plan/scope records, a completed fresh summary, 35 unique passed receipts with exit zero and stable inputs, the preserved official compiler hash, and the original warning-as-error, one-worker, M10000 commands. It requires precisely six output companions for each root, rehashes all 210 included companions and each compiler log, checks included owned-input hashes and their inherited-record bindings, and requires both original driver logs.

All original included files, including any additional bounded cache-provenance records, are covered by the manifest rehash. The verifier does not install or rehash the compiler binary, and omitted dependency binaries cannot be rehashed from this bounded packet. Its report explicitly says so. Original stable-input records are verified as records; they are not relabelled as a new dependency-cache admission or kernel replay.

## Complete audit and mathematical boundary

The pinned original `EquationIntegrationAudit.lean` blob is `38e006f9ea72a210ad29a00774e31a11a457f6d1`. I compared its actual output/checking logic with the verifier.

The new checker requires the exact ordered 265 public declarations, including name, actual owner and kind, complete nonempty rendered types and no ellipsis. It requires all 57 expanded definition bodies in the saved order, bound to their public definition owner. It requires unique actual-origin declaration rows, consistent public/export/private/type-fingerprint bindings, all 34 owner summaries and one matching overall summary. Every declaration's recorded recursive axioms must be among `propext`, `Classical.choice` and `Quot.sound`; owner and overall counts/sets are recomputed from those rows. The saved transcript corroboration must equal the actual fresh audit log and its rows.

The original Lean checker, preserved and source-pinned, performs the actual environment-origin, public-export, closed-type/body and recursive axiom checks. The Python verifier independently checks completeness, bindings and consistency of its output; it does not re-run Lean or claim to derive the elaborated types from source by itself.

The complete public types and expanded bodies still require independent mathematical inspection against the original action and paper. The verifier always reports `independent_mathematical_review: pending` and `full_action_acceptance: false`. Its successful job would establish integrity and record consistency within the stated scope, not final mathematical acceptance.

## Source import graph

The graph reconstruction does not infer the source closure from the potentially broader inherited artifact namespace. It fetches an isolated bare Git object view at the exact producer commit, rehashes that commit, checks its root tree against the API pin, and checks the full project tree against the independent API tree.

Each visited source is read as a Git blob, bounded, rehashed to its Git identity and assigned its SHA256. The nested-comment/string-aware lexer and import rules were compared to the reviewed analyzer at commit `d92059a5f356a3e652b60f7b5110242a108cac14`, blob `c25f3f6817e8ce03724c4e7b07695088f4f34830`. The iterative dependency-first traversal checks cycles and completeness without imposing Python's recursion limit. Selected-root source hashes must also equal the original common plan.

The emitted inventory records exact modules, paths, blobs, hashes, bytes, direct imports, source classifications and dependency-first order. The count is derived, not forced to match an earlier graph. The readback-main and named current-main-change memberships are explicitly reported. This is a source graph only; package/configuration pins are checked separately, and no package artifact or compiler result is manufactured.

Preservation of pinned main 0909d32d is not a claim that the final intended landing preserves whatever main exists later. That separate current-main reconciliation remains explicit.

## Execution isolation, credentials and failure behavior

The isolated workflow has only contents:read and actions:read permissions. Its push filter and job guard both require the dedicated execution branch; the review branch cannot run the job. Sparse checkout obtains the reviewed verifier/note/pins, actual HEAD is checked against the event, and Python runs with `-I`. There is no dependency install, Lean/Lake invocation, cache operation, source upload, commit, issue/comment, release or artifact publication.

The Python downloader strips Authorization, cookies and proxy authorization on a cross-host redirect and permits only ordinary HTTPS redirects without embedded user credentials or unexpected ports. Network errors suppress URLs. The temporary Git view has one fixed HTTPS origin, disabled redirects/hooks/credential helpers/replacement objects/outside configuration, and authentication only in a child environment. No archive-controlled remote or command is executed, and child stderr is suppressed to avoid signed URL or credential leakage.

TERM after 25 minutes and a 20-second KILL grace precede the 30-minute step and 35-minute job limits. No success packet is synthesized after interruption. Source-object subprocesses share the timeout process group and their own bounded cleanup; no separate compiler process exists.

The lossless output uses 3,072-byte Base64 chunks with per-chunk and whole-stream hashes, lengths and ordered indices. Workflow-command parsing is disabled while data streams are printed. The complete audit log is included, together with manifest, plan, summary, strict results, inheritance, scope, corroboration, inventory and the reconstructed graph. A report line alone is insufficient: later review must recover every chunk, require matching stream boundaries and the final complete-stream marker, and retain the actual successful verifier job identity. Missing/truncated streams or an interrupted job are incomplete evidence.

## No invented phase raw-publication gate

I checked the exact original action, AGENTS.md, current phase CONTRACT, phase PR #143 acceptance scope, `ci/lean/README.md` and `docs/build-cache.md`. They require fresh checks, exhaustive audits, source/input/output binding, independent original-contract/artifact review and durable accepted evidence. I found **no phase-specific rule requiring permanent publication of the raw ZIP itself**. The common build documentation says to save important accepted evidence in the existing durable evidence format; it does not prescribe permanent raw-ZIP republication.

Accordingly, this review adds no such prerequisite. Actual original-archive integrity review plus durably preserved complete reports/transcript/source/output/input bindings must be assessed on their merits. Publishing exact owned phase raw bytes later may be useful or separately chosen, but it is not made mandatory here by importing another contribution's approval process.

PR #134's explicit rejection of publishing its artifact 16288050965 remains its own exact block. This verifier selects the phase workflow's original artifact, reads already published predecessor source as source and never downloads or republishes that blocked peer archive. It does not complete the peer's publication, replay or merge process.

## Landing/status disposition

The prior boundary report pins the actual unchanged blueprint rule that a Formalized node cannot await an unfinished `needs` input. Root's chosen disposition is explicit: **keep the original phase node Open while its sole equation-continuity prerequisite remains Open**. No Conditional rewrite or other status change is needed or proposed.

After complete independent evidence/contract acceptance, the primary 33-source construction may land as the completed deduction from that exact predecessor interface. Its concrete adapter remains a separately verified integration against ce64. The selected-family application is not thereby on main until the separately owned predecessor and adapter can land normally. Do not merge the integration wholesale, import peer source silently or bypass the peer publication block.

### Final scope

The exact final recipe has no remaining concrete source-level blocker found in this review. It is ready for a separately reviewed real producer-pins input and then the authorized read-only hosted verification. Actual execution success, complete stream recovery, original-artifact acceptance, full elaborated-type/body/origin review, final mathematical acceptance and current-main landing reconciliation remain unclaimed.

Related boundary report: [non-author-phase-landing-and-predecessor-boundary-36152f99.md](https://github.com/gexahedron/unit-vector-flows-lean/blob/62c15019a49a8b3db2cb72d49e377d35e165ce6f/blueprint/evidence/continuation-physical-phase-20261209-0b33/reviews/non-author-phase-landing-and-predecessor-boundary-36152f99.md).
