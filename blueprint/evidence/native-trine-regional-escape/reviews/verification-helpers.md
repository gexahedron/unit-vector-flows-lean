# Independent preflight review of compact-escape verification helpers

## Decision

**GO for the isolated hosted verification run**, using the immutable proof
pin `7660e3b31cee04c668e2c07e58f6f3dd16ac57f6` and the helper hashes recorded
below. No execution-blocking defect was found in the workflow, preparation,
source policy, bootstrap, scheduler, compiler recipes, or evidence collector.

**Final artifact acceptance remains conditional.** The current independent
artifact verifier has two concrete coverage gaps described below. They do
not weaken the reviewed runner, but its final acceptance must either use a
reviewed corrected verifier or add explicit independent review of the
omitted bindings. They need not delay the hosted compiler run.

Reviewer: `/root/frontier_review`, 6 December 2026. None of these helpers was
authored by this reviewer. No helper was executed against a build directory,
no compiler was started, and no remote workflow was started by this review.
Only source reads, exact byte/hash comparisons, immutable Git-blob reads, and
Python AST parsing were performed.

## Exact source pin and publication consistency

The five expected roots are exactly:

1. `JainFirst.Pairwise.NativeTrineRegionalSeparation`
2. `JainFirst.Pairwise.NativeTrineRegionalEscape`
3. `JainFirst.Pairwise.NativeTrineRegionalEscapeFinite`
4. `JainFirst.Pairwise.NativeTrineRegionalEscapeSelected`
5. `JainFirst.Pairwise.NativeTrineRegionalEscapeAudit`

The `expected-sources.json` commit and each of its five SHA-256 values were
independently checked against `git show` at the immutable proof commit.
`targets.txt` matches the same ordered list. Every one of the eleven entries
of `hosted-publication.json` has content and SHA-256 equal to the exact local
helper file reviewed here. The pin helper reads source bytes from the commit
object, not from a possibly dirty worktree. It writes only the preparation
files in this session's own build directory and performs no upload or CI run.

## Isolation and ownership

The workflow is a pull-request workflow targeting the common verification
base, with a job condition admitting only head branch
`codex/trine-compact-escape-verification-20261206-ecb52` in the same repository.
Its concurrency group is specific to this lane and PR, with cancellation
disabled. The workflow token has read-only contents permission; both
checkouts disable persisted credentials.

`ci_common.guard` requires GitHub Actions, a GitHub-hosted Linux runner, the
exact repository, pull-request event, own head branch, common base branch,
and same-repository head metadata. Prepared operations additionally check
the run-specific workspace marker, immutable proof checkout, compiler binary
SHA-256, and all owned source hashes.

`prepare_ci.py` runs this guard before any filesystem mutation. It refuses
already existing logical workspace and toolchain-parent paths. Only then
does it create a disposable runner worktree and, if necessary, remove the
listed unused hosted SDK directories. Thus the retained producer-style
absolute paths are new logical paths on the disposable runner, not an
instruction to edit any active shared session. The builder separately
rejects execution outside this exact hosted job before creating output
directories. All peer-reuse functions are disabled and `SHARED_BUILDS` is
empty.

No helper writes the common base branch. The helper publication is to the
owned validation branch, and new cache progress uses the owned
`trine-compact-escape-v1-linux-x64-ecb52-run-...` key.

## Cache and external dependency boundary

The workflow restores only:

```text
base-conservation-v1-linux-x64-1cabafaff1e8a0c9833e419511dd08a774218a27-db7f559d05795e7a-run-47634734963-attempt-1
```

It uses `fail-on-cache-miss: true`, no restore-key fallback, and an explicit
post-restore comparison of the matched key. The inaccessible sibling PR's
regional-zero cache key is not used. Whether the exact base checkpoint is
available is established by the actual restore; this preflight does not
claim to have downloaded it.

A restored cache is transport, not proof acceptance. The runner validates
the cache's recognized source/compiler epoch and every eligible project
receipt against current source/configuration/direct-import artifacts and
all six output parts. Dependencies are recursively validated first.

The external bootstrap checks the exact ten package revisions, URLs,
configuration files, toolchain release, archive byte count and hash, and
Lean binary hash. It rejects a missing external cache part and has no
external proof-source-build fallback. The allowed cache-tool bootstrap is
separate from proof compilation. The evidence explicitly records these
official external caches as an inherited foundation, not a fresh replay of
their proof kernels.

## Fresh owned roots and recursive changed-source replay

Before compilation, the runner archives any old owned receipt and removes
the current receipt plus all six owned output files. It invokes the queue
with all five targets in the strict-root set. Consequently each owned root,
including the audit, receives a fresh invocation with `-j1`, `-M10000`, and
`-DwarningAsError=true`.

The six required output parts are `.olean`, `.olean.private`,
`.olean.server`, `.ir`, `.ilean`, and `.ir.sig`. A successful exit without
all six does not count as success. Receipts bind the exact compiler recipe,
working directory, source/configuration/direct-import snapshots, compiler,
execution environment fingerprint, log, and all output hashes.

`source_policy.py` compares current project sources to the immutable base
and seeds every changed module together with the owned roots. The builder
marks all dependents in the actual closure and requires a fresh recursive
source certificate for each affected module, even when an intermediate
compiled artifact has identical bytes. The certificate includes source
hashes, package options/configurations, root configurations, compiler hash,
and ordered recursive imports. A direct-input-only receipt cannot discharge
an affected module. Final collection checks the entire affected closure.

This source policy is byte-identical to the inspected regional template.
The builder differs from that template only in its owned-branch guard. The
other execution-helper changes are lane names, schemas, evidence names,
target inventory, proof pin, and the specifically chosen base cache key.

## Bounded memory retries

The reviewed builder admits a retry only for an inherited project module
whose normal cap is 4096 or 6144 MiB, after a stable failed direct invocation
in the current queue with the exact bounded memory-exception diagnostic.
Owned strict roots are rejected by both the admission and invocation paths.

There is at most one retry per eligible module. The failed receipt and log
are size-bounded, hashed, copied to history, and embedded in the retry
envelope. All other workers must drain; admission requires at least 12048
MiB available for the isolated 10000 MiB invocation. The second command is
verified to differ only in its `-M` value. Source, direct imports,
configuration, compiler, environment, strictness, recursive replay
certificate and run identity must remain identical. Failed or inadmissible
second attempts are fatal. No changed Lean option, proof source, or strict
flag is an allowed retry mechanism.

## Independent artifact verifier: strengths and required follow-up

The current verifier is `verify_escape_candidate.py`, SHA-256
`6be5311297a3118bce34aee1c8072aa3723b8c2622d58966c063f76ce19f33a5`.

It requires provider metadata as a CLI input; validates the completed
successful run/job/artifact, exact workflow and helper commit, provider ZIP
digest and size; rejects duplicate/unsafe ZIP paths and symlinks; hashes
every manifested archive member; verifies exact owned sources, all thirty
owned output parts, current-job strict receipts and timestamps; recomputes
project import headers and recursive source certificates; and checks the
four-origin, thirteen-public-theorem exhaustive audit transcript against
the standard three axioms. Provider metadata must actually be obtained
independently through the GitHub connector: the JSON declaration alone is
not authentication.

Two follow-ups are required before treating that verifier as a complete
independent acceptance of the stated operational contract:

1. **Inherited retry envelopes are not independently validated.** The
   general project command check currently accepts any positive `-M` value
   and does not inspect `memoryRetry`. The owned-root loop correctly
   requires `-M10000`, fresh strictness and absence of `memoryRetry`, but the
   inherited baseline budget / one-shot retry evidence is not checked.
   Add independent validation of exact ordinary budgets and the full
   inherited retry envelope, or separately review every actual retry
   receipt and its failed-history evidence. The runner itself already
   enforces the full contract above.
2. **The builder hash needs an explicit published-helper binding.** The
   verifier checks the bootstrap helper hash against the helper commit,
   but does not yet compare `bootstrap['builder_sha256']` and the recorded
   logical `build/lean_build.py` source snapshot to the published
   `lean_build.py` blob. Add this comparison so the archived planner/builder
   is explicitly bound independently to the reviewed immutable helper.

These points were reported to root and the helper author before activation.
They are acceptance-evidence issues, not reasons to mutate the reviewed
runner or delay its compilation. The corrected verifier must itself be
frozen and independently reviewed before final use. No blueprint status
promotion follows from workflow success or this preflight alone.

## Exact helper hashes

Paths beginning `hosted/` are relative to this session's `build/` directory.

| File | SHA-256 |
| --- | --- |
| `hosted/.github/workflows/trine-compact-escape-validation.yml` | `f4955988cd093aaa212b2211e1419e8842612db9246e1f99d19cd65557dc18bc` |
| `hosted/.github/scripts/trine-compact-escape/expected-sources.json` | `851ec1f7787f1fecaf6ed5b415ac7d02bbeff727a1a3d397460316cd23d6cdce` |
| `hosted/.github/scripts/trine-compact-escape/targets.txt` | `4d99fe9f9420e5afc8a58d52641208897f194ad86a6cb34556d1ea8c88f28bf5` |
| `hosted/.github/scripts/trine-compact-escape/bootstrap_external.py` | `b657dad49bc3593d295c39bc1c9304d1f54b73a69dab06f86b44dc181625e4e5` |
| `hosted/.github/scripts/trine-compact-escape/ci_common.py` | `380de28e7d6f44c06fc82cfed3ed9bddbb8298813ba67aea879fea2527a042a3` |
| `hosted/.github/scripts/trine-compact-escape/lean_build.py` | `62a1c38b970769a2c2702693f737ea8abb0f976ce7aa3428f8839708fc95f106` |
| `hosted/.github/scripts/trine-compact-escape/package_evidence.py` | `4b2c6175ff55dc4a84b7e1776afcda0e6bfd44d36fd193e49ecd1d9a3560b5e0` |
| `hosted/.github/scripts/trine-compact-escape/prepare_ci.py` | `54594211f2e7dacc1f4c4dbd9eeea4c46bed43f18b93eb53d95aec12ae79b8b8` |
| `hosted/.github/scripts/trine-compact-escape/run_validation.py` | `87beb72e2a2def454583eb84cac66a9f8be36ddb8a9267911159b3e1ce5e38e1` |
| `hosted/.github/scripts/trine-compact-escape/source_policy.py` | `f26a300e75a16f7a9141268428e7ba72451467003d34744c83bc8bf11a383cef` |
| `hosted/.github/scripts/trine-compact-escape/stamp_cache.py` | `6fb8a60459aecebd79d672f81aa05045937a4150523c6aadfef556f416561715` |
| `pin_hosted_proof.py` | `482ffa85a8367b5daeb910ad6c57a83bc0f61d406a6423ac095313b2af9cf9c5` |
| `verify_escape_candidate.py` | `6be5311297a3118bce34aee1c8072aa3723b8c2622d58966c063f76ce19f33a5` |
| `hosted-publication.json` | `4addb076348f3d1fdd1d147dee6d0fa24816938b373090fc58ccec88b9c9facd` |

All ten Python sources (eight hosted modules, pin helper, independent
verifier) parsed successfully using `ast.parse`. This syntax check did not
import or execute guarded helper code.
