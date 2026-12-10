# Fixed b048 diagnostic dependency export

This is a bounded transport for diagnosing the observed MovingProduction elaboration timeout. It is not a proof producer, fresh gate, or action-acceptance mechanism.

The initial reviewed helper cc5c3524879ece74f830523f1fec31c4ef5c6c71 is an additive sole child of b04852ffd796549a1ed70b2445fc0f5987f8464c. Its push-only trigger branch was created at that commit, but fresh run and check discovery remained empty. This narrowly reviewed successor pins both ancestry edges (HEAD to cc5c to b048), checks the same six additions against b048, and is intended for one normal fast-forward of the existing trigger branch. The initial preparation branch does not match the workflow push selector. Only the separately reviewed trigger branch codex/23c584-fredholm-diagnostic-cache can run it, and the helper requires attempt 1. There is no workflow_dispatch entry, repository write permission, cache-save step, source build fallback, main/PR mutation, or automatic publication.

## Exact inputs

The request fixes failed run 48616803581 attempt 1, job149403859764, workflow448439328, artifact16444574827, proof3407bd78, and the complete outer and inner byte/hash identities recorded in effa8f4059a702f1ef1eb3f6581ed480163d2c08. The 107,399-member standard checkpoint is fully authenticated and installed by the unchanged pinned tools/lean/ci.py in a new diagnostic state. The original compiler SHA256 db7f559d… and ABI46bc52e7… are checked; controller/configuration and all50 proof input identities remain fixed.

Both complete module inventories are exact bytes: 2,334 project prefixes (SHA256bf4780ba…) and44 missing external prefixes (42TauCeti and2Mathlib, SHA256f17f287b…). The failing Production module itself is excluded. Source identity comes from the b048 Git tree and the exact manifest revisions; the helper independently hashes every selected source and each locked package configuration.

## Native selection without a mathematical build

The standard checkpoint stores native content-addressed recipes and artifacts. An ilean's module name alone does not select the current source-compatible recipe. The helper therefore lets the pinned Lake implementation compute the original source/dependency input hash:

lake --no-ansi --no-build build +Fixed.Module:irArts ...

The command contains exactly the fixed2,378 module targets. LAKE_RESTORE_ARTIFACTS is true and LAKE_ARTIFACT_CACHE is unset. The pinned Lake default reads but does not write the cache; the helper rejects any explicit cache override token in every root/package configuration. The complete isolated restored cache is made read-only before configuration loading, and every original cache path/hash is rechecked unchanged after materialization. No --wfail is used because old cached warnings are diagnostic provenance.

Configuration loading is explicitly separate: standard lake --keep-toolchain env true may elaborate Lake configuration files. The pinned mathematical module build action checks --no-build before executing a compilation callback. A missing or stale mathematical recipe fails the diagnostic export; it never falls back to compiling a Lean proof source.

For every selected module, the native fetch trace must name an original checkpoint recipe. Its complete descriptor tuple must agree with that recipe. Each supplied .olean, .olean.private, .olean.server, .ilean, .ir and .ir.sig companion must equal the original checkpoint SHA256, and the ilean module identity must match. One-element native olean arrays are accepted only for non-module outputs; three-element arrays require the module flag and preserve olean/server/private order. Optional absent companions are recorded explicitly, with no unbound files admitted.

## Bounded outputs and consumer boundary

The export contains at most40 independent tar.gz parts including metadata part00. Each compressed file is capped at63MiB, leaving at least1MiB for the provider ZIP envelope below64MiB. Parts use canonical regular-file paths and deterministic metadata; no symlink or executable payload is emitted. The metadata preserves the full authenticated checkpoint inventory, source identities, native trace/recipe choices, complete per-companion hashes, provider identity and exact data-part hashes. A failed helper emits only an explicit incomplete diagnostic report; it never labels a partial transfer complete.

Part00 supplies metadata. Data paths are overlay/project/JainFirst/... and overlay/packages/{mathlib,TauCeti}/.... These are transport paths, not a ready-made LEAN_PATH: a partial Mathlib or TauCeti directory must not be prepended in a way that hides retained package modules. The local consumer must validate the part hashes and all retained donor companions, then create a fresh isolated diagnostic namespace. Shared caches remain untouched.

The source preparation checks are limited to Python/YAML syntax, frozen inventory identity, exact fixed request/guard consistency, and the concrete pinned Lake schema/guard review. No helper execution, artifact download, cache installation or mathematical compilation is claimed by this preparation commit.
