# Identity-face bounded compiler helper

This helper belongs to verification-only PR #206. **Do not merge it.** It changes only its own workflow, scripts and control record; it does not modify mathematical sources or the common build controller.

## Exact inputs

The proof checkout is pinned to `193c60d08219743fc2ba860c5f354a3ea880b15f`. The contribution contains 19 implementation roots, one Audit, 105 public heads and 23 expanded contract definitions. The control record pins all 49 owned/dependency source blobs and their direct imports.

The authenticated baseline remains run 48169698680, artifact 16223281123, source 8dff0128950400292d98f16e584be93e058ac31e. Its ZIP SHA-256 is `c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f`. The existing donor restorer checks the producer, full ZIP/inner hashes, compiler/platform/configuration identity and the complete standard checkpoint inventory before invoking the unchanged common restorer. A newer main run is not assumed compatible merely because its source configuration matches.

## Bounded compilation

The helper first verifies each complete external import boundary with native Lake `--wfail --no-build`, using the ABI-specific cache directory. Only a passing boundary permits its explicit warmup stage:

| Stage | Allowed project modules |
|---|---:|
| Readout/radius parents | 5 |
| Moving readout and gauge | 16 |
| Relative section, including CompactCoefficients | 8 |

The exact names and source blobs appear in `ci/cache-transport/identity-aa863.json`. No stage exceeds 20 modules. Every stage is planned with explicit `--module` arguments, without `--base` or `--all`, and built using unchanged `tools/lean/local_ci.py`, one worker and 6000 MiB per worker. Source/configuration checks surround every command. Failed or missing external boundaries skip that stage; compiler failures remain recorded while other independent checks continue.

The 19 owned modules are then considered in dependency order. Each direct-import boundary must pass its own native no-build check before the common driver may compile that one module. This produces useful exact-source diagnostics when higher analytic parents remain unavailable. It does not assert that all owned roots or the action passed.

The full contribution fresh check runs only after all non-owned imports are qualified and all 19 incremental owned modules passed. It includes the original contribution’s Audit and unchanged exhaustive contract checks. Compiler evidence still requires independent mathematical and original-contract review before any action-status change.

## Evidence and cache preservation

The workflow immediately uploads per-stage and per-root plans, source hashes, native probes, raw compiler logs and common-driver summaries after checking. It also uses the unchanged common checkpoint writer when free runner disk exceeds the native cache’s logical size by 1 GiB. That checkpoint is cache/progress only; its marker distinguishes the proof source commit from the helper workflow producer. Packing failure or insufficient space is reported separately.

The old 143 transport chunks are not exported again. No local cache surviving an executor reset is assumed. Partial diagnostics and cache hits do not constitute full proof acceptance.

Timeout handling sends SIGINT first so the unchanged common controller can run its cleanup for the separate Lake process group. A 30-second grace period precedes the final SIGKILL fallback. The helper itself changes no common controller code.
