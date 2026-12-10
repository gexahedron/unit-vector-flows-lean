# Independent build-helper review

Reviewer: session `ea068c728e33` independent `claims_review` agent.
Scope: source review of the two owned helpers, their donor admission checks,
compiler recipe, and interaction with the unchanged common fresh checker.
This is not proof acceptance or a claim that the fresh gate has completed.

## Reviewed exact sources

| Helper | SHA256 |
| --- | --- |
| `tools/lean/continuation_injectivity_ea06_build.py` | `afeb89b9b611ccdf5d313f3035f143d525f3505564f96c84d0e683ee0d16d9c0` |
| `tools/lean/continuation_injectivity_ea06_fresh.py` | `b416157b13e8a2865d8990c36496e2b1a55c311c7479c0e5de2696520e877d06` |

`git diff --exit-code 3743428f6731f92240cbec759b8eb67904d9543e --
tools/lean/ci.py tools/lean/local_ci.py tools/lean/lean_gate.py` succeeded:
the common planner, compiler gate and fresh checker remain unchanged.

## Result

No remaining source-level blocker was found for the recorded private output
paths and ordinary Python invocation. The initial review findings below were
fixed before this source clearance.

1. The producer manifest is pinned to SHA256
   `9039886e9de6ee88bcc85a40200ea0170920caa40da14abb5064c9850f57491b`.
   Its source graph, provenance, native hydration and inherited output inventory
   are checked against that exact manifest. Reuse requires identical source
   inputs, configuration and compiler, a closed compatible dependency graph,
   and all six original output facets with matching hashes.
2. The official runtime inventory is pinned to SHA256
   `0110afd45f743f85e7e5bb1a5ad52406524157d9e74766efc054ec3c56a8b31d`.
   It binds the official release archive and provider metadata. The fresh
   wrapper rechecks the full required runtime before and after the common gate;
   both complete qualification records must agree. Only absent static/object
   or auxiliary executable files not used by the direct elaboration are
   permitted omissions.
3. External source and output inventories have a fixed SHA256. Every required
   package checkout has the pinned revision and no tracked modifications.
   Donor Git status calls set `GIT_OPTIONAL_LOCKS=0`, preventing index refresh
   writes during this read-only inspection.
4. Diagnostic receipt reuse now binds the exact module, source path, all six
   exact private output paths, and the complete compiler recipe. The allowed
   recipe uses the pinned official compiler, `-DwarningAsError=true`, `-j1`,
   a positive `-M` resource bound, and the expected `-o`/`-i` paths. It contains
   no weakened trust flag. Source, direct import facets, logs and outputs must
   match. The running diagnostic helper is hashed before and after each check.
5. The fresh wrapper accepts only this action and the owned
   `ContinuationInjectivity` implementation/audit namespace. It invokes the
   unchanged common planner and `_strict` checker, and requires the resulting
   root set to equal the manifest's implementation and audit roots exactly.
   Owned roots are freshly elaborated rather than inherited from diagnostics.
6. The common fresh namespace excludes every owned basename and companion
   before borrowing dependency hardlinks. Compiler destinations therefore
   cannot alias donor-owned outputs. The common checker binds borrowed outputs
   before and after the run, then removes only its private borrowed links.
   The wrapper additionally binds the entire transitive qualified/diagnostic
   artifact map, sources, runtime, configuration, helper files, contribution
   manifest and qualification document across the run.

The recorded default mutations are confined to
`/home/agent/jain-ea06/build`, this isolated checkout's private `.lake` view,
and `/workspace/library-files/jain-ea06-common`, plus the already shared
compiler admission lock. Donor package, project artifact and runtime bytes
are read through verified paths and are not overwritten. The helpers do not
run a donor Lake build or replace common build controls.

The public evidence must preserve the actual invocation and output paths.
Changing command-line state directories, environment output overrides,
helpers, manifests or compiler recipe requires checking the resulting scope;
this review does not authorize an arbitrary alternate invocation.

## Acceptance boundary

Successful execution of this controller would supply bounded fresh compiler
evidence. The exhaustive actual-origin axiom/type audit, original mathematical
contract review, artifact reconciliation and final integration review remain
separate gates. The diagnostic receipts alone do not close the blueprint action.

## Independent checkpoint-2 packet verification

The independent reviewer read the archive without extracting it or changing
any donor files. The reviewed packet is
`checkpoint-2/progress.tar.gz`, 2,108,267 bytes, SHA256
`6f94bf6a16e7daebb0c2eea63691ef5591a9897eff26f3376556c4987438280e`.
Its external manifest SHA256 is
`ac68d39027b2b25b3fafb2ca18bbc07a16106038634fab661c32b95f47db8e55`.

The checksum file matches the archive. The archive has exactly 128 listed
files and its byte-identical embedded manifest, with no duplicate member,
nonregular member, absolute path or parent traversal. Every listed byte
count and SHA256 matches. Every recorded source snapshot and compiler log
matches its receipt. All eleven successful diagnostic receipts have exit
code zero, stable recorded inputs, the pinned compiler identity, and exactly
six output facets whose archived bytes match the receipt. The archived
namespace consists exactly of these successful outputs; borrowed baseline
binaries are absent.

One unsuccessful `ManifoldShiftIntegral` diagnostic is retained with a
nonzero exit code and no credited output facets. Its reconstructed historic
source matches the exact SHA256 recorded by that failing compiler receipt.
The later research source is separately labelled and receives no proof credit.

This verifies the packet's stated diagnostic-progress content. It supplies
neither a successful final-module build nor fresh audit/action acceptance.

## Evidence packer: initial review pending corrections

The initial `tools/lean/continuation_injectivity_ea06_evidence.py`, SHA256
`e3f7dea0b540ee30fcdf8d96aae66fdf9e815616dd4ff43f5ecd09f86a7ad29a`,
was independently read before final use. It was **not cleared** to emit a
complete final package. The reviewer requested these corrections:

- Require the complete owned diagnostic source/recipe/log/facet inventory;
  do not silently call a package complete after skipping missing or changed
  owned outputs. Historical receipts without later helper attribution remain
  explicitly historical, without manufacturing replacement metadata.
- Reconcile the fresh plan, contribution, provenance, source, compiler,
  exact output paths, output hashes and logs. Status fields alone must not
  allow a packet with missing or changed final artifacts to be called complete.
- Bound the supplied run to the private common-run scope and exclude any
  remaining borrowed binary bodies before recursively packing it.
- Pin the official runtime-authentication metadata and verify that the
  packer, current sources and controls remain unchanged while gathering them.

These are evidence-integrity conditions, not extra mathematical premises.
The unchanged common checker remains the compiler gate. The revised packer
requires a separate exact-source review before final execution.

## Revised evidence packer source clearance

The revised packer was independently read and cleared at SHA256
`9d14451dc7a47d2e7fdc30335eac521a50c70fb8014a4ce73d67fb9685273ed0`.
The diagnostic and fresh helpers retain their previously reviewed hashes.
This clearance applies to the private default common state
`/workspace/library-files/jain-ea06-common/runs/` and an unused output
directory under this contribution's validation directory.

Complete packaging requires current owned diagnostic sources, exact strict
recipes, stable inputs, pinned compiler, bound logs and all six private
output facets. Legacy missing helper-attribution fields are explicitly
labelled as historical; they are not silently attributed to the later
helper. The mandatory fresh run has exactly the manifest's thirteen roots,
the exact wrapper command, matching source/plan/contribution/qualification
bindings, and all thirteen strict source, compiler, recipe, log and six-facet
records rechecked against actual bytes. Its inherited namespace has stable
borrowed inputs and no borrowed owned output, and its remaining strict
namespace is exactly the fresh owned facets.

The packer additionally reconciles complete before/after transitive source,
configuration and dependency-artifact maps, current helper bytes, the actual
archived runtime qualification and the pinned official runtime authority.
Owned source and control/packer bytes are checked again after gathering.
Its archive separates historical sources/diagnostics, current sources,
private diagnostics, donor metadata and common-fresh artifacts. Donor
baseline binary bodies are excluded. Existing packets are not overwritten.

Actual final run, emitted audit and archive reconciliation remain pending.
The packer's compiler-only label does not grant mathematical action
acceptance, and its exact bytes must remain frozen or be reviewed again.

## Executor reset and lost fourth diagnostic packet

Before the reset the reviewer independently observed the fourth diagnostic
packet at 19,887,963 bytes and SHA256
`f0e37feee786d4cc1f0a70525a9ae208667be5fff786642d3a800845cd05e541`.
The read manifest had SHA256
`ebbb4cfc3a4a6da0f354a4dbef17cd66e50e91ae5c1f24d1bbfc9ed2fab54538`,
`common_fresh = null`, ten passed owned roots, seven packaged prerequisite
passes, a failed `RetainedFamilies`, and blocked `Paper` and `Audit` entries.
The packet's full member-by-member verification had not completed. The
archive was neither uploaded nor buffered before the private workspace
was lost. It therefore remains a historical size/hash observation, not an
independently accepted packet or a reproducible final build certificate.

The earlier checkpoint-2 review is preserved by its immutable published
source record. The cleared helper source hashes remain source-review
results; they do not establish that a later executable run or missing
artifact passed. Fresh owned-root and exhaustive-audit results must be
produced again and their actual archived bytes reconciled before any
mathematical action acceptance.
