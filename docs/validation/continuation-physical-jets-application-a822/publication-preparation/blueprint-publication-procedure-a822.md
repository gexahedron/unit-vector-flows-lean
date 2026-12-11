# Target-only blueprint publication procedure

**Preparation only. No blueprint status, source-audit acceptance, or publication has been changed.** This procedure is for use after the repaired implementation, exhaustive application audit, original-contract review, and source-bound hosted evidence review have all passed. A compiler failure or an unfinished audit leaves this action Open.

The target is `continuation-maps--breaking-physical-jets`, “Converge the physical jets of the coherent continuation recoveries.” The latest main observed in the preceding read-only coordination check was `60e808a671e742c07fa49545a5c8bb7c0c133638`. That observation is not a permanent integration baseline: obtain main again immediately before integration and again before publication. Its accepted peer finite-energy metadata must be preserved.

## 1. Required gates before any promotion

1. Establish the exact final repaired proof commit and the exact implementation hashes for all 12 owned roots plus `ApplicationAudit`. The original `f7a5042` hosted run failed during incremental compilation and cannot serve as success evidence for the repairs.
2. Obtain successful standard checker evidence with the prescribed fresh owned-root stage and the exhaustive module-origin/private/recursive-axiom application audit. Cached or restored dependencies are resources, not acceptance. Preserve the final run and attempt, source identity, receipts, logs, and strict evidence. Verify the actual audit inventory and public type/definition output; do not copy anticipated counts into an acceptance record without reading the successful output.
3. Independently review that evidence and the original action contract, including all retained families, both endpoint signs, all native maps and original labels, the untranslated central component, and the whole supplied sequence. The old checked core remains an unmodified dependency; it is not newly owned work.
4. Recheck issue #152 and open PRs for a competing claim or an already published result. Fetch latest main and preserve every peer change. Any change to the original target contract requires new coordination and contract review rather than silently updating the archived contract.

This procedure and its scope guard do not perform or replace these mathematical gates.

## 2. Integrate on current main before editing metadata

Use a separate integration checkout, based on the freshly observed main commit, to integrate the final accepted proof/evidence commits. Preserve current main's metadata and source reviews, including finite-energy acceptance that was absent from the older application proof baseline. Resolve any overlap explicitly; do not transplant an old complete `milestones.json`, catalogue, or receipt.

Record the exact current-main SHA as `BASE`. Record the original-action archive at `docs/validation/continuation-physical-jets-application-a822/original-action.json`. The contribution manifest remains `ci/lean/contributions/continuation-physical-jets-application-a822.json`, one original action, 12 implementation roots, and one audit root.

## 3. Exact metadata edits

| File | Permitted action-scoped edit |
| --- | --- |
| `blueprint/milestones.json` | Update only the node with the target ID. |
| `blueprint/atomic/catalogue.json` | Apply the identical target-node update; preserve the other catalogue entries and `sourceEvidence`. |
| `blueprint/evidence/complete-source-audit.json` | Update only `activeContracts[target]`, append new owned-source fingerprints, recompute `statusCounts`, and add a uniquely named `continuationPhysicalJetsApplicationA822` record. |
| `blueprint/evidence/continuation-physical-jets-application-a822/` | Optional new action-owned evidence/review records, with exact final source and successful build identities. |

The intended status is **Conditional**, subject to the actual acceptance review, because this node consumes the original upstream correction/recovery/equation/energy conclusions. The status is not Formalized merely because the implication has no nonstandard Lean axioms. The repository builder rejects `proved` when an input is not `proved`.

Preserve the following target fields verbatim: `id`, `legacyId`, `title`, `group`, `paper`, `paperLabel`, `statement`, `assumptions`, and `needs`. More strictly, preserve every field other than `status`, `files`, `evidence`, and `conditionalOn`. Keep the original citations at the start of `files`; append the implementation/audit paths from the explicit manifest. State the actual proof and remaining premises in `evidence`, with links to the reviewed record.

Keep the four original prerequisite IDs, in order:

1. `continuation-maps--breaking-coherent-corrections`
2. `continuation-maps--breaking-smooth-recovery`
3. `continuation-maps--breaking-physical-equation`
4. `continuation-maps--breaking-finite-energy`

The proposed `conditionalOn` entries must name those same four nodes and explain the actual theorem input from each. They must retain the same correction family, selected problem, allowed breaking, original weight, preglue, frames, phase, restored map and native recovery. Only thresholds may increase. Do not insert physical convergence, a derivative bound, compact confinement, or a new chosen recovery as a premise. The precise final `hypothesis` text is an outcome of the pending original-contract review, not decided by this preparatory report.

For `activeContracts[target]`, record the actual checked declarations and material hypotheses in `sourceChecks`, preserve prior review history, and append `continuationPhysicalJetsApplicationA822` to `reviewBasis`. Recompute `nodeSha256` by the unchanged builder rule:

```python
generated = {'sources', 'mathReferences', 'mathContext', 'mathReferenceNote'}
record = {k: v for k, v in node.items() if k not in generated}
digest = hashlib.sha256(json.dumps(record, ensure_ascii=False, sort_keys=True).encode()).hexdigest()
```

All 13 owned source paths must have exact final fingerprints in `sourceSha256`. Do not overwrite an existing peer/source fingerprint. If a necessary unmodified dependency is not already registered, explicitly review and register it as a dependency; the guard requires its path through `--allow-new-source` to make that addition visible. Existing receipt keys and every other `activeContracts` entry stay identical.

The new top-level acceptance record must bind the final proof commit, actual source hashes, successful hosted run/attempt, standard checker results, exhaustive audit evidence, independent contract/evidence reviews, and the unchanged original statement and inputs. It must distinguish the old core dependency from the 12 new implementations. No success fields may be populated from the failed first hosted run.

## 4. Frozen structure and presentation

Do not edit any of these files:

- `blueprint/frozen.json`
- `blueprint/frozen_layout.json`
- `blueprint/layout_areas.json`
- `blueprint/frozen.lock.json`
- `blueprint/template.html` or `blueprint/archive_template.html`
- `blueprint/math-references.json`
- `blueprint/atomic/manifest.json`, decisions, coverage, or preserved historical snapshots
- the builder or layout scripts

The frozen structure includes each node's `id`, `title`, `group`, and `needs`, plus proof-area groups. The frozen SVG and area inventory preserve every node position, edge, panel, and prerequisite ordering. The original paper statement and assumptions receive the stronger exact comparison described above.

The public header remains the project title, status legend, proof-area navigation, and zoom/Fit controls. Do not add a revision, producer, replay, verification, platform, or archived-route banner. Normal legend counts and status colours will update through the builder.

## 5. Rebuild the actual blueprint

After the final metadata/source-review edits, run the unchanged command in the integration checkout:

```sh
python3 blueprint/build.py
```

Do not pass `--freeze` or `--relayout`. The ordinary builder validates atomic catalogue equality, preserved history, the full proof DAG, frozen inventory/layout, action premises, source-review digests, every registered source hash, and mathematical reference bindings. It writes the actual `blueprint/index.html` and `blueprint/dependency_graph.svg`.

The builder also deterministically rewrites `blueprint/archived.html` and `blueprint/bundled.html`; with unchanged active IDs/titles and preserved history, those files must be byte-identical to current main. Any diff there is a blocker for this target-only publication. Do not replace the real index with a preview.

Open nodes get a bold border precisely when every original input node has status `proved`; the normal build recalculates this predicate. A Conditional result is not counted as a Formalized prerequisite.

## 6. Read-only target-only scope guard

The prepared helper is `/home/agent/jain-a822/review/blueprint_scope_guard_a822.py`. It reads exact Git commits and writes only an optional report outside the repository. It has no publication, metadata mutation, Git push, or remote API operation.

After rebuilding, make a reversible local candidate commit in the integration checkout, record its exact SHA as `CANDIDATE`, and run:

```sh
python3 /home/agent/jain-a822/review/blueprint_scope_guard_a822.py \
  --repo /absolute/path/to/integration-checkout \
  --base EXACT_FRESH_MAIN_SHA \
  --candidate EXACT_LOCAL_CANDIDATE_SHA \
  --expected-status conditional \
  --report /home/agent/jain-a822/review/blueprint-publication-scope-final.json
```

The guard requires the base commit to be an ancestor of the candidate. It rejects deletion of any existing blueprint file, changes outside the five allowed existing files, or new blueprint files outside the action-owned evidence directory. It compares all other 790 active records and all other 1,292 catalogue records, their order, all unrelated JSON data, every peer source-review entry, existing source fingerprints, frozen files, templates, history, and reference metadata. Counts are read dynamically, so newly integrated peer nodes are also protected if the repository's structural rules permit them.

It also checks the actual published index data, source digest, status legend and unchanged template; all peer published node data including generated source records; the exact status styling and readiness predicate of every SVG node; and equality of SVG geometry, edge attributes, labels, and layout after removing only validated status decoration. Its output explicitly says `mathematical_acceptance: false` and `compiler_acceptance: false`: it is a scope result only.

Preparation validation: Python syntax and a no-change comparison of proof snapshot `f7a5042` against itself passed, preserving 790 peer active nodes and 1,292 peer catalogue nodes. The saved `blueprint-scope-self-check-v1.json` is **not** a publication check and uses status `open`. The mandatory publication invocation uses the then-current main baseline and `--expected-status conditional` after the accepted repaired proof and actual rebuild.

The final prepared guard has SHA256 `0c9ec95000b37b088d7b24a6a7855cca99ccd4b1cbcf69ce19c15604fbf2befb`. Independent review exercised two valid controls and fourteen malformed synthetic views: both controls pass and all fourteen malformed cases are rejected. The tested checks include exact ordered and unique 12-plus-1 module roots, all four original needs, every existing and added receipt fingerprint against candidate Git bytes, exact published node ordering and source records, preserved target review history, and unchanged generated mathematical reference fields including their presence. The hash-bound review is `independent-blueprint-guard-review-v3.{md,json}`. This resolves the identified preparation defects; it does not replace a real candidate run, the unchanged blueprint builder, compiler evidence review, or original-contract acceptance.

## 7. Final review and publication

Independently review the resulting source/evidence digest bindings, original target statement, all four conditional premises, target-only guard result, and actual rendered page. Recheck remote main immediately before publishing. If main advanced, integrate its changes and repeat the unchanged builder and scope guard against the new baseline; never force an old metadata snapshot over peer work.

Only then publish/merge the reviewed candidate and link its actual successful proof evidence. Any issue/claim completion message should state the remaining upstream conditions and the actual accepted result. This preparation grants no acceptance and creates no need to change the paper.
