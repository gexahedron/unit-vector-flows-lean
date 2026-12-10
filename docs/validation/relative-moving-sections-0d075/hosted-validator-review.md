# Independent hosted-validator review

Reviewer: `claims_scout`. Claim #170; action `continuation-analysis--parameter-sections`.

## Decision and scope

The reviewed helper is suitable for the proposed scoped execution. This is a review of the workflow, cache restoration, provenance gates and invocation of the unchanged common strict worker. It is not a successful Lean build or mathematical acceptance. The eleven implementation source files still exactly match the independent source-review snapshots at this review.

The helper branch checks out its validator separately from the exact requested proof commit. Its workflow has read-only repository/action permissions, does not persist checkout credentials, and runs the repository's existing `ci.plan` and `ci.strict_check` on the explicit eleven implementation roots and one audit root. It does not modify the proof branch's CI files. The common worker excludes every owned output from its borrowed namespace, compiles in dependency order with warning-as-error, and records the actual source, compiler, imported-artifact, log and output hashes.

The execution trigger is limited to pushes to `codex/moving-sections-validation-0d075`, with manual dispatch retained. `PROOF_SOURCE_SHA` defaults to the exact frozen proof commit `7111b973ca114feec5f479d374e32fcfe90ae160`; both the proof checkout and validator use that same value. A manual override still passes the validator’s exact-commit check. This change does not broaden permissions or alter the proof branch.

## Findings resolved before dispatch

The first draft restored Mathlib without TauCeti. The final reviewed helper restores the pinned TauCeti revision through its original public service with `--no-build`, requesting the 555 direct TauCeti artifact boundaries. It checks all locked package HEADs and clean tracked sources. There is no TauCeti proof-source build fallback.

The Mathlib restore uses the separately derived, pinned 299-target frontier covering all 5,396 Mathlib/cache dependency modules in the complete implementation closure. The independent graph check including the audit found the same frontier. Only the pinned cache tool and its tooling prerequisites may be compiled by this bootstrap. `MATHLIB_NO_CACHE_ON_UPDATE=1` is set before package restoration so the package hook cannot initiate an additional whole-library download.

The requirements reader accepts the original gzip or the ordered six-part concatenation. I independently checked that the six parts concatenate byte-for-byte to the original 1,529,131-byte gzip. Both compressed and uncompressed SHA256 hashes are pinned. A missing, reordered or changed part fails before restoration.

The initially uncertain archive coverage is now resolved. The original checkpoint inventory, authenticated inside the accepted PR97 evidence, has SHA256 `1d992e0aa61e767851dd9cdeb3d726d24532e57e84f7a9925f7d8f5594c69a8b`; its archive metadata binds it to inner TAR `105364e819f2c6acb6d572bd8d480fb00ef121fcb7c34094f8e8bd43c54bf29c`. All 14,724 desired parts of the 2,454 PR77 inherited modules occur in that exact inventory. The other twelve parts are the actual PR97 readout outputs. The coverage report has no missing or conflicting variants. This inventory check does not replace the helper's hash checks of the downloaded ZIP, inner TAR and actual extracted bodies.

The GitHub credential is restricted to fixed-repository artifact API requests. The signed redirect fetch omits it; cache subprocesses omit it, and the Lean/checker environment removes it after downloads.

## Gates retained on the hosted consumer

The consumer verifies the exact Lean binary, pinned original artifact provider/run/size/digest, original archive bytes, inner checkpoint TAR, all 21,054 required project/external-boundary artifact parts, and every selected original receipt's source/configuration/import/log inputs. It requires successful stable original recipes and preserves their schema and hashes. Historical recipes authorize dependency acceleration only.

It then verifies the common plan matches the exact eleven-root contribution and its audit, saves the proof sources/configuration/common worker, and runs fresh checks. All twelve owned roots remain subject to fresh compilation. Original historical output receipts are not substituted for owned-root evidence.

## Remaining acceptance

A complete hosted run must still pass every executable gate. Independent review must reconcile the full audit log with the fifty required public heads, thirteen expanded bodies, actual-origin census, and recursive axiom inventory; compiler results alone do not provide this reconciliation. The original action remains Open because the relative completed-zero smooth/native local atlas has not yet been proved. The completed weak-zero equation is accurately narrower.

The exact reviewed helper hashes, coverage-report hash, input counts and pending acceptance boundary are recorded in `hosted-validator-review.json`. A later change to those helper bytes requires reviewing the change; no successful compiler or audit result is asserted here.

## Second scoped run: exact source-pin change

The next helper revision `f1570ae19e8aa55511aea57a648b1ae64dfd7532` changes only the default `PROOF_SOURCE_SHA` from `7111b973ca114feec5f479d374e32fcfe90ae160` to the independently reviewed repair checkpoint `8557e54401d9f591244da5bdba4681010a1d7056`. Reversing that one replacement reproduces the exact previously reviewed workflow SHA256. The validator, permissions, triggers, and common checkout/validation variable are unchanged. The new workflow SHA256 is `84c236ada8002a285e1dba204751f84bff380feddddb2aba5ec1227d5f7620f8`. Fresh results for run `48408102041` remain pending.
