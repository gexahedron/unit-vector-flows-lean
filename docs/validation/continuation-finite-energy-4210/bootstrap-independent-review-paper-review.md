# Independent review of the finite-energy bootstrap controls

Date: 2026-12-09  
Reviewer: paper_review, independent of the control author cache_validation.  
Reviewed commit: `e33830337d2d2ca03060b50ada5665c4b0e578ef`, based directly on proof commit `a85dae74dca74188be2acc09288f8dc205b528cc`.

## Verdict

No source-level blocking defect found. Activating the identical reviewed workflow bytes on the existing PR148 branch is suitable. The common build/checkpoint tooling and all seven proof sources remain unchanged.

This is a source review of the bootstrap and evidence transport controls. The accelerated run, its fresh compiler results and the actual audit transcript still require inspection. The exporter deliberately preserves failed progress and labels its output as compiler evidence requiring independent axiom and original-contract review.

## Exact reviewed bytes

| File | Git blob | Independently recomputed SHA256 |
| --- | --- | --- |
| `tools/lean/continuation_finite_energy_evidence_4210.py` | `89ae2327f3b947f4278b4ef23f250a77e1999d1d` | `b563bcb5cc09d47b17646d2bc524986fe755f923b6e42abf1fd860403f6f8b6a` |
| `docs/validation/continuation-finite-energy-4210/bootstrap-workflow.yml.txt` | `159f2aabdc4fc01b9368f112d161ba476bdb2b45` | `495f705a292596ac96228977745b593c63961497bfc7822881ec3fd38092b125` |

The supplied `bootstrap-local-syntax-review.json` has blob `c6b47e7d8e881959d580e0b11260a0c479cb74f6`. Its recorded hashes match these exact files and it reports successful Python, embedded-donor-Python and YAML syntax checks. I read and checked that report; I did not repeat optional syntax tests.

## Original source and actual integration binding

The helper pins SHA256 for the seven implementation/audit sources, contribution manifest, three compiler/dependency configuration files, common checker, compiler gate and common workflow. All 14 hashes agree with my independent reads of the immutable proof reference.

It checks those working files against the pinned values and checks the helper, activated workflow and pinned files against the actual checked Git commit. It also checks the exact contribution action and ordered six implementation roots plus Audit.

The hosted identity must be the genuine PR148 event from the expected same-repository branch. The actual checkout must be the two-parent PR integration recorded by `GITHUB_SHA`, with its second parent equal to the genuine PR head. The event base must be an ancestor of the actual first parent; the original proof reference must be an ancestor of the PR head. The actual first parent becomes the checked planning base.

This matches ordinary PR checkout behavior without replacing GitHub identity fields. The final evidence records the actual source/merge, original proof reference, workflow source, run/attempt, PR head and both bases.

## Donor authentication and isolation

The donor is pinned to successful common Lean CI `48169698680/1`, a main push at `8dff0128950400292d98f16e584be93e058ac31e`, artifact `16223281123`, name `lean-checkpoint-1`, size `3599096777`, ZIP SHA256 `c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f`.

I independently verified those provider fields before this review. The donor's common checker, gate, workflow and configuration bytes are identical to the proof reference's corresponding files.

The workflow rechecks the exact run-attempt API and artifact API, including repository, head, successful status, artifact/run association, expiration, size and digest. It hashes the downloaded outer ZIP, requires its exact two fixed entries, rejects directories, nonregular/encrypted entries, bounds member sizes and checks the authenticated inner checksum.

Before restoration, it checks the bounded first tar marker and its exact schema, source commit, producer repository/run/attempt/event/SHA/workflow SHA, cache-progress acceptance label and compatible ABI. The unchanged common restorer then checks the complete archive inventory, safe paths, regular members, file hashes, full compiler/configuration identity and conflicting destinations.

The donor is restored under `.lean-ci/donor-48169698680`, while its content-addressed cache goes to `.lean-ci/cache`. The current producer's own runs remain under the normal `.lean-ci/runs`; donor receipts cannot become the current selected run.

An authenticated donor receipt is retained when the bootstrap download occurs. On a hit of the dedicated compatible cache prefix, the matched key is recorded instead. Standard Lake dependency tracing determines reuse; no duplicate raw inherited-artifact requirement is added.

## Unchanged compilation gates

The workflow installs the pinned compiler, checks the original common infrastructure, plans with the verified actual integration base and the exact contribution manifest, restores locked packages and the official mathlib cache, and invokes:

`python3 tools/lean/ci.py build --plan .lean-ci/plan.json --fresh --jobs 1 --memory-mib 10000`

The common checker retains ownership exclusion, warning-as-error compilation, dependency-ordered fresh roots, source/import stability checks, original compiler and import digests, raw transcript hashes, and owned output hashes. No common control or proof source is patched.

The exporter rejects a plan whose roots, audit list, base/comparison base, source commit or compiler identity differ from the checked scope. Its source check is repeated at evidence packaging.

## Complete scoped evidence and acceptance boundary

The exporter retains the current run's full logs and JSON receipts plus all owned fresh output facets. It excludes borrowed strict-namespace files in the same manner as the common packer. Source/control bytes, the activated workflow and exporter, and the optional authenticated donor receipt are included.

It rejects symlinks in run material and unexpected evidence paths; enforces a 384 MiB uncompressed budget and 128 MiB transfer budget; records every retained file's byte count and hash; and rechecks file hashes while creating the archive. The archive has its own checksum. No repository write permission is requested.

The existing common build step must succeed. A small uploaded evidence artifact or a successful exporter step alone cannot establish that the proof passed, because packaging intentionally also runs after build failure.

For acceptance, independently inspect all seven strict records and their raw owned facets/logs, stable inherited inputs, and the complete actual Audit transcript: 24 public heads, six implementation origins, three contract bodies, and recursive axioms confined to `propext`, `Classical.choice`, and `Quot.sound`. Retain the separate original-contract/type review.

The earlier receiver for the original common PR148 run remains tied to that original producer. This custom workflow has a distinct producer path and evidence schema; its eventual evidence review must bind this actual producer and these reviewed controls.

No proof source or existing workflow was changed and no workflow was activated or dispatched by this independent review.
