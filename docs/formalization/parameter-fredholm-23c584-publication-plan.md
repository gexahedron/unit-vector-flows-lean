# Prepared publication procedure for parameter Fredholmness (23c584)

**Preparation only.** The action `continuation-analysis--parameter-fredholm`
remains Open. This document and the disabled request template do not assert
proof acceptance and do not modify any active blueprint record.

The template is
`ci/lean/relative-parameter-fredholm-publication-23c584.template.json`.
Its `enabled` field is false and all acceptance/publication pins are absent.
No publishing workflow is added or triggered by this preparation. A later
publisher must reject the disabled template and every missing pin before
making any metadata change.

## Existing native patterns inspected

The source reference for this preparation is current main
`0de5c122393fa1a0a7ad9e4b5f973a2b122d461c`. Reuse these reviewed patterns, with new independently reviewed
pins for this action:

- `tools/lean/continuation_injectivity_ea06_materialize_final.py`,
  Git blob `763b545ae453929c1871752742c1d94904285eaf`: apply an approved
  target-only metadata delta without network or Git mutation, run the unchanged
  builder, then require a complete generated-page comparator.
- `tools/lean/continuation_limit_uniqueness_publish_268b.py`,
  Git blob `7b2ce9eaa96b8f97adc03229ea7a3c00ff877add`: authenticated evidence
  recovery followed by an exact file inventory and an ordinary feature-branch
  push whose expected parent is checked.
- `tools/lean/continuation_finite_energy_metadata_publish_4210.py`,
  Git blob `5be6848e1c0584db0899d0d2df014213801fa78c`: compare the complete
  proposed Git tree and use a non-force push with an expected-old-ID pre-push
  check; no unrelated tree entry may change.

The current blueprint builder is Git blob
`ab5c36853cf263b5d3e3b8d00fbec0909bb3b6f7`. Its
`structure`, `fixed_graph`, `reviewed_action_digest`, and
`validate_source_review` functions define the live structural and evidence
checks. It is not to be edited for this publication.

Do not reuse another action's hard-coded source IDs, acceptance decisions,
metadata deltas, changed-file inventories, or structural-revision permissions.
In particular this publication has no permission to refreeze or relayout.

## 1. Bind actual proof acceptance before preparing a delta

Fill a fresh reviewed request only after the explicit contribution gate and
independent evidence review have succeeded. It must name:

- the exact accepted proof-source commit and executed workflow commit/path;
- the exact workflow run, attempt and job;
- the exact contribution manifest Git blob and its full root inventory;
- the authenticated artifact ID, producer run/attempt, byte size and digest;
- the fresh plan, fresh summary and complete origin/axiom inventory, each with
  its exact file hash;
- the immutable evidence-recovery report, original-contract review and
  independent evidence review, each with a commit, path and hash;
- the accepted source inventory, including owned implementation/audit modules,
  relevant project dependency fingerprints, and pinned external/configuration
  inputs established by that validation.

The currently prepared source scope is **36 implementation roots and six
audits, 42 roots total**, under the single action above. A result for the old
38-root source is insufficient for the active identity-compatible selector.
If a concrete compiler repair changes the reviewed scope, update these pins
and obtain the corresponding independent review before publication.

Read actual `ci.py` summary fields and record their exact strict/fresh success
values in the request; do not invent schema names or infer acceptance from a
green dependency build, a cache hit, audit lines in a failed build, or a previous
source commit. The recovered evidence must show the original root lists,
fresh execution and recursively checked actual-origin inventories.

The mathematical acceptance must cover all nine original paper cases, the
literal active selected moving section, its original identity regularity,
the same original weights and both fixed Hilbert coordinates. Numerical index,
positive-neck universal onto, zero recovery and atlas coverage remain separate
actions.

## 2. Acquire and pin current main without losing parallel work

Use a fresh isolated hosted checkout. Fetch current main through native Git and
record its exact commit as `publication_base_commit`. Start the publication
candidate from that tree after the accepted proof sources have been integrated.

Verify accepted source/configuration fingerprints against the checkout and
verify the integration relationship to the accepted source. An intervening
change to a required proof dependency requires review or a new proof gate;
an old source ID is not a license to overwrite the current source.

Snapshot the original target record using the unchanged builder's
`reviewed_action_digest`; record the exact metadata and frozen-file hashes.
Compare every peer node, peer source-review record and shared evidence entry.
Do not start from an old generated page or old milestones snapshot.

If current main changes before the final publication push, stop and rebase the
candidate onto the new main, regenerate its approved metadata delta and complete
render comparison. Do not copy the old full JSON/HTML blobs over the new tree.

## 3. Prepare one approved metadata delta

The only action whose status may change is
`continuation-analysis--parameter-fredholm`. After acceptance, the proposed
internal status is `proved` (displayed as Formalized).

Preserve the target's ID, title, group, full statement, original hypotheses,
dependencies, selected-witness roles and mathematical references. A newly
discovered narrower theorem or remaining hypothesis is a failed acceptance
gate, not grounds to revise the action contract during publication.

The precise allowed metadata edits are:

1. In `blueprint/milestones.json`, replace only the target's status, source
   files and evidence fields with the approved record.
2. In `blueprint/atomic/catalogue.json`, make the identical target replacement
   and add only the new `relativeParameterFredholm23c584` source-evidence packet.
3. In `blueprint/evidence/complete-source-audit.json`, replace only
   `activeContracts[TARGET]`, add the reviewed owned source fingerprints and
   this action's evidence packet, and recalculate status counts from all live
   nodes. Every peer contract review and peer status must remain unchanged.
4. Preserve every existing source fingerprint except an exact separately
   reviewed update required by an already existing source file changed in this
   contribution. In particular `SelectedIdentityAdoption.lean` was changed to
   retain the state Fredholm proof; if it is already globally fingerprinted,
   bind its accepted new bytes explicitly. Do not delete its fingerprint or
   refresh unrelated stale source hashes to make the builder pass.
5. Add only the authenticated, bounded acceptance evidence documents named in
   the request. Record their hashes and exact source/run/attempt bindings.
6. If a checked documentation count sentence must change, replace only an
   independently reviewed unique span. Derive counts from the current tree;
   never hard-code the counts from this preparation.

No `needs` arrow, witness supplier, peer status, graph node, frozen position,
layout panel or archive record may be added, removed or altered.

## 4. Rebuild and compare the actual full publication

Run native standard-library Python in the hosted checkout:

```text
python3 -B blueprint/build.py
```

Use neither `--freeze` nor `--relayout`. The real output must be
`blueprint/index.html`, with the actual SVG in
`blueprint/dependency_graph.svg`. Do not deliver a separate preview page.

The independent full-output comparator must establish:

- `blueprint/frozen.json`, `frozen_layout.json`, `frozen.lock.json`, and
  `layout_areas.json` remain byte-identical.
- The node and edge inventories are identical. Every node's geometric
  coordinates, every arrow subtree, the viewport, panels and area geometry
  remain unchanged.
- Every peer node's mathematical metadata and status remain unchanged. The only
  styling changes permitted are the target's new status styling and the
  builder's derived ready-border/tooltip recalculation for Open dependents
  whose inputs have all become Formalized. Those dependent nodes remain Open.
- The entire embedded data payload agrees with the approved milestones, source
  audit and references. All source hashes match the accepted checked files.
- All HTML outside the permitted embedded payload, generated timestamp/digest,
  status legend counts, and approved SVG styling is unchanged. The original
  blueprint header policy remains intact.
- Preserved archive/bundled outputs and all unrelated tracked files remain
  byte-identical. Unexpected generated changes fail the comparison.
- Status counts reflect exactly this one transition, using the current main
  baseline, and the complete tracked change set equals the approved path list.

Keep the builder's actual UTC timestamp in the result. Do not normalize
unreviewed portions of the page away before comparing it.

The expected core changed paths are the three metadata files and the actual
HTML/SVG pair. Any additional evidence or count-document path must appear in
the separately approved exact inventory; the list is not an open-ended
directory whitelist.

## 5. Publish through native Git after review

Save the complete small comparison receipts and file inventory, including
SHA-256 and Git blob IDs for the generated HTML/SVG. Independently review the
actual candidate tree before publishing.

Use the reviewed native publisher pattern to commit the exact allowlisted tree
and make an ordinary, non-force push to the isolated publication branch. Check
the expected old branch head and recheck current main immediately before that
push. A changed lease must abort; do not retry by force.

Do not send the multi-megabyte HTML, SVG or metadata body through an MCP
create-blob call. Build and commit those bytes on the hosted runner, then
publish through native Git. GitHub API calls may read or report small immutable
metadata, source IDs, file hashes and receipts.

The publisher itself must not merge a PR, push main, change another action or
claim new proof acceptance. The parent can merge the concrete reviewed
publication after its final source/evidence and current-main checks.

## Prepared state

Only this procedure and a disabled request template are being saved. No source
acceptance values are filled, no publishing workflow is present, and no active
blueprint file has been changed. The accepted diagnostic reader for the old
validation job is a separate read-only workflow and supplies diagnostics only.
