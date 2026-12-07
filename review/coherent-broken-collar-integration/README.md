# Review-only broken-collar integration preparer

This is a new reconstruction. It is not the earlier local-only preparer whose
SHA-256 was 48edc1e71897bfb4efe7716211aa96523fb4f0a21ccb4e81f48dc77b880cd204.

**Only action:** `collar-coverage--broken-collar`.

The script stages metadata for review. It does not apply changes, run Lean, run the
blueprint builder, commit, push, merge, or manufacture compiler acceptance.
Publication of this review branch grants no blueprint status. A Python AST syntax
check has passed; none of the preparer's modes has been executed.

## Reviewed boundaries

- Preserve all 24 incoming prerequisites, in their original order.
- Preserve the original statement, assumptions, witnesses, title, group, paper
  references and all other target fields except status, file citations, evidence
  and conditionalOn.
- Preserve every unrelated milestone and catalogue record, all unrelated source
  audit contracts, existing source fingerprints, coordination records and frozen
  structure/layout files.
- Keep the same F, a and delta across the actual coherent families. The original
  rate remains in the retained initial T and packet; the ordinary family type is
  not separately indexed by a rate.
- Claim only the punctured broken-strip collars. Sequence coverage, FullConverges,
  original Sobolev realization, overlaps, disc collars, boundary-weight identities,
  NativeEndGluingAcceptance and the final conjecture retain their separate scope.
- Leave the physical-jet and compact-escape edges in place. The helper does not
  revise their ownership or status.

The eight fixed owned source hashes and seven-origin / 52-head audit contract are
embedded in the script. A changed owned source or changed builder needs another
review of the preparer. Consumed upstream repairs may use a new accepted proof
commit without changing the eight owned sources.

## Inputs and trust boundary

Use a clean isolated checkout containing the exact accepted Lean/configuration
bytes and the current main blueprint. Source integration is a separate preceding
operation. This preparer never copies or overwrites a Lean source, configuration,
source manifest or another owner's work. It rejects a mismatch.

The operator must fetch and pin current main immediately before preparing the
integration checkout. The baseCommit is the clean committed source-integration
candidate: it contains the accepted source bytes and the unchanged current-main
blueprint. It need not be the raw main SHA, since main may not yet contain the
accepted source contribution. Source integration and its comparison against
current main are separate preceding checks. The script binds the checkout HEAD
to this candidate and checks the separately observed latest-main action JSON
against its target record. It has no network access and cannot independently
know whether a remote branch has advanced. If main changes before the intended
publication, refresh the candidate and repeat preview and independent acceptance.

Required input artifacts:

| Input | Required binding |
|---|---|
| Latest action JSON | Exactly the action record in the selected checkout |
| Accepted checker result | coherent-broken-collar-independent-acceptance/v2; status accepted-exact-scoped-artifact; exact proof commit, provider/run identity, eight fresh strict roots and 48 output parts |
| Full project inventory | full-source-authentication/v1; exact accepted hash; every consumed project ancestor plus lean-toolchain, lake-manifest.json and lakefile.toml |
| Contribution source manifest | Exact bytes of blueprint/evidence/native-coherent-broken-collars.sources.json; fixed owned eight and exact upstream source hashes |
| Independent action acceptance | Actual separate review of the concrete preview, including its hashes, unchanged contract and preserved inputs |

The checker result must come directly from the independently reviewed checker
artifact after every provider, source, compiler-receipt and audit gate passes.
A candidate record, a successful-looking log excerpt, source authentication alone
or a failed/unfinished run is not an accepted checker result.

The preparer verifies the accepted report's schema and bindings; it does not
repeat the archive checker or authenticate a reviewer's personal identity.
The caller supplies the real accepted report and real separate action review.
The checker report's official-external-cache and inherited-project-receipt trust
boundaries remain explicit in the staged evidence.

All consumed project sources/configurations must match the complete accepted
inventory, not just the contribution manifest. Manifest support sources that do
not belong to the consumed closure are still matched to their published bytes;
their presence in the manifest is not a claim that they were freshly compiled.

## Preview

Keep the preparer and its input/output artifacts outside the integration checkout
unless they already belong to its pinned base commit. Output directories must be
new and outside the checkout. The command performs read-only checks and writes
only proposal.json in the requested review directory.

```sh
python3 "$COLLAR_PREPARER" preview \
  --checkout "$COLLAR_CHECKOUT" \
  --base-commit "$COLLAR_INTEGRATION_BASE_SHA" \
  --proof-commit "$COLLAR_ACCEPTED_PROOF_SHA" \
  --node "$COLLAR_LATEST_NODE_JSON" \
  --receipt "$COLLAR_CHECKER_REPORT" \
  --project-inventory "$COLLAR_PROJECT_INVENTORY" \
  --source-manifest "$COLLAR_SOURCE_MANIFEST" \
  --out "$COLLAR_PREVIEW_DIR"
```

No replacement repository files are produced in this mode. The proposed status is
Conditional if any of the original 24 direct inputs is unfinished; every such
input gets an explicit mathematical hypothesis. Formalized is proposed only when
all 24 already have status proved. This is recomputed from the selected checkout.

The preview includes the proposed full action, source-review contract, all direct
input statements/statuses/digests, original metadata hashes, complete tracked-file
baseline, preserved frozen hashes and the proposed replacement hashes. It also
binds the old/new aggregate status counts and original review-file registry.
The source-audit draft already registers the known accepted-receipt hash.
The independent action acceptance does not yet exist, so its one registry hash
is deliberately absent from the draft. This avoids an acceptance/hash cycle.

## Separate independent acceptance

An actual reviewer must inspect the preview, relevant theorem applications and
the accepted artifact. The preparer neither generates this decision nor supplies
a default acceptance. The review JSON must contain:

- schema = coherent-broken-collar-action-acceptance/v2
- decision = accept, action = collar-coverage--broken-collar
- nonempty reviewedBy and reviewReference
- Exact preview fields: baseCommit, proofCommit, preparerSha256,
  acceptedResultSha256, sourceManifestSha256, projectSourceInventorySha256,
  baselineActionDigest and proposedActionDigest
- proposalSha256 = SHA-256 of the exact proposal.json bytes
- preservesTwentyFourInputs, preservesOriginalContract and
  puncturedCollarScopeOnly, each explicitly true

These are required assertions from the independent review, not instructions to
create an acceptance without doing that review.

## Stage the accepted concrete transaction

Use the identical checkout, source/evidence inputs and pins. The script recomputes
the preview and requires byte-for-byte equality with the reviewed proposal before
it writes staged files. Only then does it add the exact independent action-review
hash to the source audit. The transaction binds this one permitted late addition
and the resulting final source-audit bytes.

```sh
python3 "$COLLAR_PREPARER" stage \
  --checkout "$COLLAR_CHECKOUT" \
  --base-commit "$COLLAR_INTEGRATION_BASE_SHA" \
  --proof-commit "$COLLAR_ACCEPTED_PROOF_SHA" \
  --node "$COLLAR_LATEST_NODE_JSON" \
  --receipt "$COLLAR_CHECKER_REPORT" \
  --project-inventory "$COLLAR_PROJECT_INVENTORY" \
  --source-manifest "$COLLAR_SOURCE_MANIFEST" \
  --proposal "$COLLAR_PREVIEW_DIR/proposal.json" \
  --independent-acceptance "$COLLAR_ACTION_REVIEW" \
  --out "$COLLAR_STAGE_DIR"
```

The exact seven staged paths are:

1. blueprint/milestones.json: only the target's four permitted fields.
2. blueprint/atomic/catalogue.json: identical target action.
3. The canonical source audit named by milestones.meta.sourceAudit, confined to
   the checkout's blueprint directory: the target contract, new owned source
   hashes, statusCounts recomputed from the changed milestones and exactly two
   new reviewFiles fingerprints for the accepted receipt and independent action
   review; existing fingerprints cannot be overwritten.
4. A new accepted-result copy under blueprint/evidence/.
5. A new independent action-review copy under blueprint/evidence/.
6. A new full accepted project-source inventory under blueprint/evidence/.
7. A new original action/source-review history record under blueprint/atomic/history/.

The new filenames include the accepted proof commit prefix. Existing evidence
files are never replaced. Original JSON insertion order is retained for the
three existing metadata files so unrelated records stay out of the diff.
The source manifest itself remains unchanged.

The stage directory also contains proposal.json and transaction.json outside the
repository file tree. Neither is automatically applied. No claim has been
released and no tracked blueprint status has changed.

## Explicit application and the real blueprint rebuild

After review, a separately authorized operator may apply only the seven staged
files in the same isolated checkout. The preparer deliberately has no apply mode.
The actual rebuild command, run from that checkout, is:

```sh
python3 blueprint/build.py
```

Use no --freeze or --relayout flag. The existing builder checks atomic catalogue
mirrors, active proof-root reachability, explicit conditional prerequisites,
source audit digests, selected witnesses and the locked graph/layout.

The normal builder writes index.html, dependency_graph.svg and historical pages.
This transaction permits content changes only in the active index and SVG.
The archived and bundled pages must remain byte-identical; any unrelated change
fails final verification and requires a separate explanation.

## Verify the applied result before publication

```sh
python3 "$COLLAR_PREPARER" verify-final \
  --checkout "$COLLAR_CHECKOUT" \
  --transaction "$COLLAR_STAGE_DIR/transaction.json"
```

This mode is read-only. It reconstructs the exact reviewed source-audit draft by
removing only the late independent action-review hash, and checks its preview
hash. It verifies the complete old-plus-two-entry reviewFiles registry and
recomputed statusCounts. It checks every staged byte hash, both canonical action
mirrors, every unrelated node/metadata/audit contract, the original source registry,
all original tracked files outside the exact allowed changes, pre-existing
untracked files, the full accepted source/configuration inventory and frozen
geometry. It also checks the actual HTML/SVG against the unchanged pinned builder
and template. It imports the exact builder module to call its read-only validation,
fixed-graph and reference functions; it never calls its main or write functions
and suppresses bytecode writes.

The verification does not itself execute or attest a builder process. The hosted
job's command/log evidence should separately show the normal rebuild command.
A green verification result is scoped metadata/render verification, not new Lean
acceptance.

For hosted operation, archive the proposal, transaction, staged tree, independent
acceptance, accepted checker evidence references, normal build log, final
verification output and proposed Git diff. Publish a candidate only to a separate
review branch after explicit review of that workflow. This preparer has no GitHub
credentials, remote writes or automatic publication path. Root reviews the
candidate diff before any later integration.

## Reviewed owned-source identity revision

The strict producer for proof `46d665db0003235fe1d1d91062c503644fc1e4ab`,
run `47752955748`, reported unused automatically included `[DecidableEq V]`
instances in the three common-collar readback theorems. The repaired Assembly
source adds exactly three scoped `omit [DecidableEq V] in` commands. It removes
only those unused theorem parameters; every conclusion, native map, proof body,
selected witness and compiler setting is unchanged.

This preparer revision changes exactly the Assembly source hash in `DATA.owned`,
from `b707f16cad4f6fe7bf7e87b98c9c73d5b51bfb1849287883adf2fa4e41daa5cb`
to `552d01202398a033675faf3cf76f88ec4722a6915e3421da0379f316361c7e65`.
The other seven owned hashes, all source-check anchors, the 24 prerequisites,
every receipt/inventory/action-review requirement and all executable logic are
unchanged. This is an explicit reviewed source-identity update, not a bypass of
validation. It grants no acceptance: all eight roots and the complete audit must
still pass at the revised source pin, followed by independent artifact and action
review. No preparer mode has been executed.
