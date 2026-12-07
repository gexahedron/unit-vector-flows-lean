# Independent review: extended hosted retained-profile validation

Date: 6 December 2026. Referee: `/root/mathematical_referee`.

## Verdict

**PASS for publication and restart of the exact frozen twelve-file workflow candidate.** No acceptance requirement was weakened. This is a review of the validation design, immutable source pins and historical resource evidence. It is not a successful compiler run, artifact acceptance or blueprint status promotion.

Reviewed candidate: `extended-staging/`, frozen by `extended-staging-sha256.json`. The referee independently reproduced all twelve hashes in `profile-mass-hosted-extended-referee-sources.json`.

- Proof source: `95de826322871c2fa10272926c538494e316ab72`.
- Workflow SHA256: `c012fa011c4a30fedf49ff561e76f325077371fa4e05a8f8d17af424593ef0a6`.
- Runner SHA256: `333957ac6893e6fe5c5b6e1683d6c95bdd3fbc4ad88df70340a6749c0f42574f`.
- Builder SHA256: `d5ae07c3bd4e5a65f98d40de44fe179b45f5ba85acce8fb6badeac6971ad9738`.

No candidate, proof source, metadata or donor cache was edited. The baseline Git object store and original diagnostics archive in the other workspace were accessed read-only with the parent's explicit direction. Reports were written only in this lane's scratch review directory.

## Exact source and configuration boundary

The six owned Lean source blobs at the immutable proof commit exactly match the earlier independent mathematical referee hashes. The target inventory contains exactly the four implementations and the two separate audits. Runtime checks require exactly six targets, exact equality with the owned resource set, and both audit targets.

The three root configuration files are byte-identical to their immutable original baseline versions at `1cabafaff1e8a0c9833e419511dd08a774218a27`, independently read from that commit's Git objects. They also match the earlier hosted producer receipts. The exact ten external package revisions in the new proof's manifest match the bootstrap's fixed package pins. The official Lean 4.36.0 archive and compiler hash checks are unchanged.

The separate proof checkout is detached at the exact proof pin. Preparation refuses an existing mirrored workspace/toolchain path, and the runtime guard checks the expected GitHub-hosted Linux environment, exact repository, pull-request event, head and base branch, same-repository head, job/source workspace marker, Git HEAD, tracked proof/configuration cleanliness, absence of untracked project Lean sources, compiler hash and all six owned hashes. The original source/configuration/bootstrap/export helper scripts remain byte-identical where no adaptation was needed.

## Exact cache restoration

The only configured restore key is:

```
cylindrical-profile-mass-v1-linux-x64-606cb5-run-47651980138-attempt-1
```

Its required marker identifies source `6d67adb2f6c0ac158d6ca6a23f09fd9cd3916e19`, original baseline `1cabafaff1e8a0c9833e419511dd08a774218a27`, the exact compiler, producer run `47651980138` and attempt `1`. `checkpoint_identity()` derives the valid complete marker and key from this explicit configuration and rejects disagreement. Supporting the older baseline-marker schema is not an automatic fallback: this candidate's configured schema, source, key and marker are exact. Cache miss is fatal, and the workflow explicitly requires the provider's matched key to equal the requested key, preventing partial-key fallback.

The prior uploaded evidence contains the old baseline marker because packaging preceded `stamp_cache.py`. The saved own-cache marker is the deterministic later output of that frozen stamping script; the parent independently checked the provider save. Restoration now checks that exact own marker before using receipts. The marker alone grants no module acceptance: every reused receipt must pass the unchanged current source, configuration, compiler recipe, direct input, log and six-artifact checks recursively.

Cache saves use only this lane's new per-run key. The inherited base key is never overwritten. Failed progress may be saved, but nonzero/stale/missing-output receipts are rejected and no successful validation candidate is produced from a failure.

## Independent source-DAG review

The referee reconstructed the project import graph from the exact immutable Git blobs with an independent header scanner and compared current blob identities against the original baseline tree.

- Reachable project modules: **3,021**.
- Changed project sources reachable from the six roots: **36**.
- Project modules requiring a current changed-source replay certificate: **39**.
- Same-source old project import headers independently compared with the first run's actual graph: **1,712**, all equal.

The source-policy script still compares against the original baseline, not just against the most recent checkpoint. Every changed source and descendant requires a genuine compiler receipt with a complete current recursive source/configuration/compiler certificate, even if an intermediate compiled artifact has identical bytes. A prior receipt with the same current recursive certificate can be reused where permitted; all six owned roots are explicitly deleted and recompiled freshly in this job. Ancestors are validated before their descendants.

The preliminary `extended-cache-overlap.json` estimate omits three owned roots: the original audit, Selected and SelectedAudit. This is not the runtime DAG or an acceptance input. The actual bootstrap explicitly requires all six exact roots in its freshly computed closure, and the runner builds that six-root closure. The independent graph report records this planning discrepancy; no source or acceptance change is required for it.

Exact inventories and the 39 replay names are recorded in `extended-independent-static-review.json`.

## Explicit resource adjustment, with unchanged acceptance

The first hosted attempt's `NativeCylindricalOriginalEndSplitData` receipt records `-M4096`, stable source/direct inputs, exit `-6`, no artifacts and a log containing Lean's `memory_exception`. The exact source is unchanged at the new proof pin. The referee independently verified all 4,115 files in the prior artifact manifest, including this receipt and log, and the prior archive SHA256.

The frozen extension also identifies eleven inherited modules with historical `-M4096` memory failures and successful `-M10000` receipts. For all twelve cases, the referee independently checked the current immutable source hash, failed receipt hash, failed log hash, actual memory exception, command cap, stable before/after inputs, and original source binding. For the eleven historical successes, the referee also checked the exact successful receipt/log hashes, exit zero, stable inputs, six-output flag and `-M10000` command. The source of the historical successful recipe is the base diagnostics ZIP; its archive and manifest hashes were independently verified. These historical diagnostics justify resource allocation and are not adopted as automatic proof acceptance.

The builder changes exactly those twelve inherited resource entries plus the three newly added owned roots. All twelve inherited entries and all six owned roots run alone with a 10,000 MiB cap; the existing scheduler requires the cap plus 2,048 MiB available before admission. Normal work retains the same three-worker memory gates. No automatic compiler retry was added; an unsuccessful invocation stops the queue with its original receipt and log preserved. The compiler command remains exact for every module, so a receipt from an obsolete memory recipe cannot be silently reused.

The independent per-case results are in `extended-independent-resource-review.json`.

## Strict roots, audits and export

The runner archives prior owned receipts, removes all six artifact parts of each owned target, and calls the existing builder with all six roots strict. It then requires a current strict receipt for every root, validates all affected source-replay certificates, parses both fresh audit logs, reruns the source/workspace guard and only then writes the review candidate.

The original parser retains its exact two owners and six public theorem heads. Fixing those owner names literally is necessary when the overall target set grows; it does not broaden the audit. The supplemental parser requires exactly two new owners, eleven required public heads, nine theorems and two definitions, the exact eleven name-to-owner bindings, unique actual-origin declarations, complete summary/declaration counts and only the standard three axioms. The frozen Lean audit itself enforces public export, actual ownership and exact theorem/definition kinds, including every private/generated declaration. A fresh successful strict audit compilation is required before either parser can grant candidate status.

The unchanged packager iterates the expanded exact source and target inventories. On success it exports all six owned sources, all thirty-six target artifact parts, both audit transcripts, all project receipts/logs and their preserved history, the current source graph and replay policy, external bootstrap evidence, exact helpers/workflow/resource documentation and candidate metadata, with a complete file hash manifest. It also exports diagnostic evidence on failure, marked without a successful candidate. An independent post-run review must still verify provider identity, all manifest members, all six current strict target receipts, audit summaries and output sets.

The workflow remains restricted to this owned validation pull request, with read-only repository permissions and the same safe branch guards. No proof metadata is automatically promoted. The existing external proof-cache boundary is explicitly retained rather than represented as fresh local compilation of every external dependency.
