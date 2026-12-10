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
