# Independent review: owned geometry cache correction

**PASS.** The candidate launcher `4fcc1a7f9fe99a6c9a9b88283842ca030552b87d` is a faithful bounded correction to `fb0a73cce5abb2557758e626b236ce18087762c3`. This review approves the isolated source change; it does not authorize a branch update, launch, or proof acceptance.

## Exact source comparison

I read both complete workflow files and the proposal `b0f5db3a2c3d8219eaa797427665020b6a8a9cd9`. Replacing the seven unique producer/checkpoint literals and the single native restore block reproduces the candidate exactly. Applying the inverse replacements reproduces the original exactly. Old/new SHA256 values are `921a2ebc4e2568bbb944d1cd97213fd5988ad565b6a52b0f217342cf5ce43706` and `2c3b408d9d36f18786090a5b1eb4195deb375440c6043f79143dd918f52f9782`.

The restore key now names source `035be677e113bfc8c5a4f16e5f58c9438787feaa`, attempt 1, while retaining the computed toolchain/configuration cache identity. The explicit generic `restore-keys` block is removed. The native-absent guard is byte-identical, and current-commit cache save, package, and upload remain byte-identical. All producer identity, archive authentication, planner, source-stability, compiler, fresh-check, manifest, and audit gates are preserved by the exact comparison.

## Independent metadata and log binding

I fetched the actual run, latest job metadata, artifact metadata, and complete decoded job log. They bind run **48763347533**, job **149908658688**, source **035be677e113bfc8c5a4f16e5f58c9438787feaa**, push event, attempt 1, the owned geometry branch/workflow, and completed/failure status. The save, pack, and upload steps all succeeded; the strict phase was not reached.

Artifact **16518509096**, `lean-checkpoint-1`, is unexpired and belongs to that exact run/source/repository. Its API size is **3,344,863,831 bytes** and API SHA256 digest is `02e0fc1ef716712edfe3b2543eef952f595dcf1ff901adb057396bf3b31ae27a`. The actual job's checkpoint production record at canonical line 3561 gives **3,344,863,473 bytes**, **94,612 files**, and SHA256 `7b46ae3810c5c725747b98c34c93d51652b6425d90702fba522b148fc84c3d9d`. These values equal all candidate pins.

The direct complete log hashes to `54519c41c33be76cf251ee1602211ba678c27fa0c568c2a066b9efafdefd151d`, matching canonical raw manifest `30292f62ca204c7eb3b13e382f1d0e8917d04c57`; it has 527,828 UTF-8 bytes. Line 1998 records the old generic-prefix hit from producer `3457495a14692575cef443df1410c23c4cba1e09`. Line 3544 records successful saving of the exact `035be...-1` native key. I also independently counted **1,222** normal Built records; this observation is not a claim that the count alone proves the cause of rebuild work.

## Restorer semantics and limits

I fetched and read `tools/lean/ci.py` at the actual producer, blob `e54aab6a61d786c96d0ea94301f92240e4296ae5`. Its unchanged restore function checks the expected checkpoint digest, exact schema/toolchain/platform/configuration identity, complete bounded safe member inventory, and every file digest before mutation. It rejects symlink destinations and conflicting existing bytes, then installs only absent authenticated destinations. Thus the preserved native-absent fallback remains appropriate; the candidate introduces no overlay on an unrelated prefix cache.

The producer's execution receipt is `eed8d27712a2bd09391abcd7d98c19791e321b9a`. This review did **not** download or independently rehash archive bytes. It checks API metadata and the actual producer's authenticated production record; the workflow retains its own archive-byte authentication at execution. Future cache availability is not guaranteed. No source, branch, control, or status was mutated by this review.

Machine evidence: `46825d2bc4e6e915cb2b13b5a4946bb84ed87408`.
