# Independent review of the final primary-contribution evidence checker

Date: 9 December 2026. Reviewer: `claims_audit`. This review concerns evidence validation, not mathematical acceptance or permission to merge.

## Exact reviewed inputs

| Input | SHA256 |
| --- | --- |
| `verify_full_contribution.py` | `1d0ef3fb1599242c63b546428b22fd6e2cca79a23150317a3c7f112645d80524` |
| Repository `tools/lean/ci.py` | `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be` |
| Current owned `Audit.lean` | `619bbc78a08d013f4d4d921d297b292fec79af518f336f59e3dd613c93c9dae4` |

## Result

The final checker matches the inspected CI schema and preserves the intended acceptance boundary. It requires the specified proof commit and tree, controller, producer run and attempt, unchanged bound sources, the complete 28 implementation roots and one audit, one complete fresh result set, and the matching latest successful strict run. Compiler identity, package lock revisions and URLs, configuration hashes, exact source hashes, strict command/output paths, warning-as-error status, stable imported inputs, and all six output companion hashes are checked.

I found two evidence-completeness holes in the initial version `9d44600785de123a5f8682ed181ab93d9a54f47b1bc78e46760b23c64a7b3ffe`. It checked the validity of owned imports that appeared in receipts without requiring each source-declared owned import to appear, and it did not inspect the inherited borrowed map for owned outputs. The root agent repaired both, and I reviewed the exact repairs. Every direct source-declared owned import must now be a prior successfully checked fresh output with all six matching absolute-path facet hashes. In addition, both the borrowed target and source paths reject an owned module basename followed by any suffix, matching the CI fresh-namespace rule. The inherited map is required to be nonempty. These are stricter completeness checks; no validation gate was weakened.

## Compatibility with the actual producer

`ci.py` resolves its repository and state to absolute paths, creates `runs/<time_ns>/strict`, and writes those absolute paths to `latest.json` and the compiler command. The checker uses precisely those recorded paths. The actual strict driver topologically orders owned imports, excludes all owned `basename.*` files from the borrowed namespace, compiles each source with `-DwarningAsError=true` and `-j1`, and records input hashes before checking their stability. Its `dependency_artifacts` function records all companions of each imported `.olean`; consequently the checker's six-facet requirements agree with the producer. Fresh Lean compilation emits the `.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir`, and `.ir.sig` companions required by the checker.

The producer's final status is exactly `strict-roots-passed-review-required`; incremental success alone cannot satisfy it. The checker accepts only one complete strict record set, ties it to the latest run, requires each record to pass, and hashes the corresponding source, log, and outputs. A blocked or failed owned record cannot pass. Record count and unique module coverage exclude duplicates or omissions.

For the audit, the checker reads the bound source's 28 origin scopes and 114 unique required public heads, then checks the recorded actual-origin rows and per-origin/global counts. Required heads must be nonprivate with the expected declaration kind and a recorded nonempty complete type representation. Every declaration's recursively collected axioms must be confined to `propext`, `Classical.choice`, and `Quot.sound`; private/generated declarations remain in the origin inventory. This evidence check complements the source review of the audit's actual-origin enumeration and does not infer a theorem's mathematical contract merely from its name.

## Genuine rejection checks

I ran the final unchanged checker against two authenticated failed artifacts using each artifact's exact source/controller/run binding. Both rejected, and the checker hash stayed unchanged across the checks.

| Producer | Result | Rejection |
| --- | --- | --- |
| `48255963264` | Exit 1 | No complete fresh contribution exists after its failed incremental build. |
| `48249383041` | Exit 1 | Its earlier contribution does not have the final 28+1 scope. |

The companion JSON records exact commands, log paths and log hashes. These are negative checks on real artifacts; no synthetic successful artifact was created or accepted.

## Remaining evidence boundary

The provider ZIP digest and the GitHub producer's repository, workflow, run, attempt and pinned controller must be authenticated separately before invoking this checker. The checker compares the bound proof identity supplied by that authenticated controller; it does not reconstruct a Git tree from the intentionally partial bound-source copy. Its 28 origins and 114 required-head inventory are read from that pinned source and must also agree with the independent contribution-contract review.

A complete successful primary artifact has not yet been checked. That real artifact must exercise the full positive path with every present gate unchanged. This review does not itself claim full native compiler acceptance, a clean exhaustive final axiom audit, action closure, or mathematical acceptance.
