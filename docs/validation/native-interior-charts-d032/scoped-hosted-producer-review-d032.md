# Independent review of the scoped hosted compiler producer

## Verdict and exact reviewed files

**Ready to run the scoped hosted check of the eighteen implementation roots and
`AuditD032`.** The producer retains the unchanged common build gates and requires
fresh checks of every owned root. Its evidence is explicitly compiler evidence
requiring independent axiom and original-contract review. This is a review of
the procedure before its new hosted run; it is not a report of build success or
acceptance of the mathematical action.

Reviewer: independent `math_scout` agent, which authored neither reviewed file
nor the mathematical implementations, consumer, audit, or common build tools.
Review date: 2026-12-09; checkout HEAD at this review was
`ab51e47a13a69c559ec3d840c177962c724a9d50`.

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `tools/lean/native_interior_scoped_evidence_d032.py` | 13,722 | `0a7ffce1f15fd7846ba362cacc763547cf5553c7af7f7fc6a91e9130aef13f25` |
| `.github/workflows/native-interior-scoped-check-d032.yml` | 12,823 | `c33f6f1c6659f4fa2918dc8b1b4a354e370e03a5a0bc4ca10e4b3507d31bcd12` |

I compared the helper and workflow with the existing
`continuation_finite_energy_evidence_4210.py` and
`continuation-finite-energy-check-4210.yml`, while independently checking this
action's actual scope and hashes. The helper's substantive packaging and
verification logic is unchanged; its ancestry anchor, contribution roots,
source pins, PR identity, paths, and evidence schema identify this contribution.

## Source, integration, and scope gates

All twenty-six pinned files match the actual current bytes. The set is exactly
the nineteen owned Lean sources, contribution manifest, three root build
configuration files, two common checker helpers, and common Lean CI workflow.
The root and audit arrays exactly equal the contribution manifest: eighteen
distinct implementations and `AuditD032`. There is no mathematical-source diff
from ancestry anchor `7db3736d5173ddd647dcea77ec7c99486326985a`.

The hosted preflight rejects changed or symlinked pinned files and additionally
requires each pin, the new helper, and the new workflow to equal their checked
commit's Git blobs. It requires the real GitHub Actions environment for
`gexahedron/unit-vector-flows-lean`, pull request 160, and branch
`codex/paper-frontier-20261209-d032`. The checkout must be the genuine two-parent
integration commit: its hash must equal `GITHUB_SHA`, and its second parent must
equal the actual PR head. The event base must be an ancestor of the first
parent, and the reviewed proof anchor must be an ancestor of the PR head.

The verified first parent becomes `CHECKED_BASE_SHA`. Both the normal build plan
and the final packager must use that exact checked base and comparison base.
The packager also requires the plan's nineteen roots, audit list, source commit,
current source hashes, and compiler identity to agree. The compatible ABI key
is fixed to `46bc52e7df9951794fac271d46a5013a`; it is calculated using the
unchanged common compiler/configuration identity routine.

The workflow is restricted to this contribution's PR branch in the same
repository. It has read-only contents/actions permissions, no persisted checkout
credentials, and a distinct concurrency group that does not cancel an in-flight
run. The new workflow is intentionally ignored by the repository's broad
workflow ignore rule, so it must be force-added when committing; its runtime
commit-byte check would reject an uncommitted substitute.

## Checkpoint and incremental-cache handling

The owned incremental-cache prefix is specific to this action, ABI, and pinned
donor. A miss restores the exact full checkpoint from run `48169698680`, attempt
1, artifact `16223281123`. The authenticated donor is the successful main push
at `8dff0128950400292d98f16e584be93e058ac31e` under the common Lean CI workflow.
The expected outer ZIP has 3,599,096,777 bytes and SHA-256
`c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f`.

I compared the complete donor-restoration program against the accepted
finite-energy workflow: after substituting only this contribution's temporary
directory, receipt schema/path, and root-count message, they are identical.
The code checks the provider run and artifact identities, head, attempt,
repository, successful status, artifact size/digest, and actual downloaded ZIP
bytes. It admits exactly two regular, unencrypted ZIP entries, validates the
bounded checksum file, verifies the inner archive's hash, and checks its bounded
initial marker's schema, source commit, producer identity, ABI, and cache-only
acceptance label. The unchanged common restorer then validates the archive's
members before installing dependency-cache candidates. A donor receipt is
retained for evidence whenever this restoration path is used.

An incremental-cache hit is recorded by its matched key and is not mislabeled
as a new authenticated donor download. In either case, normal Lake dependency
tracing remains active; no `lake --old` bypass or new alternative proof cache
is introduced. The workflow restores the locked package sources and official
Mathlib cache, then checks that the three configuration files are unchanged.
Actual donor availability and runtime download/restoration outcomes remain
future execution gates in this procedure review.

## Fresh owned checks and resource settings

The build command is the unchanged common command with
`--fresh --jobs 1 --memory-mib 6000` and the verified contribution plan. I read
the existing `fresh_project_namespace`, `strict_check`, and build logic: cached
files for every owned basename are excluded from the private strict namespace;
the common helper checks that none leaked in; all nineteen requested roots are
then compiled fresh in dependency order with warnings treated as errors.
Borrowed dependencies are hash-recorded and checked for stability. The common
cleanup removes borrowed links while preserving fresh owned outputs and their
receipts. None of these gates was changed by this contribution.

The only new runner resource step adds up to eight GiB of swap on the disposable
host, using available disk minus a six-GiB reserve. I checked its zero-space,
threshold, and upper-cap cases. It refuses an existing swap path, limits access
to the created file, and does not change any Lean proof or warning option. The
build has a 270-minute step limit inside a 330-minute job. These operational
limits can still lead to an incomplete run; they are not evidence of success.

## Packaging, bounds, and later review

The packager retains complete run JSON records, complete logs, every fresh owned
output companion present, all pinned source/control bytes, the helper and
workflow, and the donor receipt when present. It rejects symlinks and unexpected
run file classes. Its prefix test includes only exact owned module basenames;
borrowed dependency files are not included as purported fresh outputs. Their
original input/inherited inventories remain available in the evidence.

The listed payload is limited to 384 MiB before packaging; the resulting gzip
archive, including its manifest, is limited to 128 MiB. Every included file has
a recorded byte length and SHA-256, and is rehashed after being added to the
archive to detect packaging-time changes. The final archive hash is written
separately. The complete compiler identity, checked integration/source, original
proof reference, PR/run/attempt metadata, exact owned/audit roots, build status,
cache key, and donor identity are recorded.

Packaging is attempted after a build failure or interruption as well as after
success, so a failed run can preserve diagnostics. The manifest reports the
actual build status and whether strict results and borrowed inventories exist;
it does not convert an incremental pass, cache hit, partial run, or emitted
archive into mathematical acceptance. Artifact upload requires successful
packaging. Incremental progress is saved only after the small evidence step in
the workflow's ordering.

I independently checked Python syntax, YAML structure, embedded donor/swap Python
syntax, the exact source pin set, root scope, unchanged donor restoration code,
cache-prefix scope, fresh-build command, and failure-evidence conditions.
Successful execution must subsequently be reviewed against the actual hosted
provider/run evidence and complete archive, including all nineteen fresh-root
records and the exhaustive actual-origin audit output. The original paper
contract and the still-relevant trine-selection prerequisite remain separate
mathematical acceptance gates.
