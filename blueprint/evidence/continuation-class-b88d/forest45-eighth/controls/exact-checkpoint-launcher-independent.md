# Independent review: eighth forest exact-checkpoint launcher

**PASS for the bounded candidate and its current producer binding.** This receipt does not authorize dispatch, a ref change, or proof acceptance.

- Path: .github/workflows/continuation-class-forest-b88d.yml.
- Old launcher: 6b9c34317d56059d5083af18d6b092246a8a0a72.
- Candidate: 70b24ae053fa56baff01b440ea675096be797939.
- Candidate SHA256: cc326e856946702d87c48cd909c972d7a4e94b43666ef130ff09480c16016ebd; 14,961 UTF-8 bytes.
- Proposal: 8b0ec6a2cffccbef171ab6bf80a02a9c21b9e260.
- Execution/cache receipt: 03c2f6a04b1516553dc9a68eca1ca7e4fdf6d46b.
- Independent machine report: c34520dbf79c734c07f2528dd4858df27d3dac2d.

I read both complete launchers. The candidate is exactly the specified eight-region transformation, and reversing those eight replacements recovers every old byte. Each old/new region occurs once. The actual workflow fetched at a3492f0be0d14dac68662aea4504881d12eef43b is exactly the old launcher.

The first replacement pins native restore to the actually saved key
`lean-v1-46bc52e7df9951794fac271d46a5013a-a3492f0be0d14dac68662aea4504881d12eef43b-1`
and removes the generic restore-prefix block. The remaining seven replacements advance only producer run/source, artifact identity/outer size/digest, and inner checkpoint size/digest.

## Independent actual evidence

I fetched current GitHub run metadata and the run's job/artifact lists. They identify completed failed push run **48766651866**, attempt **1**, job **149919965743**, original owned workflow/branch, source **a3492f0be0d14dac68662aea4504881d12eef43b**, and unexpired artifact **16536795723**, named lean-checkpoint-1. Both artifact repository identities and source/branch/run match the producer.

The artifact metadata reports 3,626,540,361 bytes and outer digest
`1a3ece3000c8bea3de3107c6306b7a7a482b5a399868dc6c1e254c1d67fba6e7`.

I independently fetched and concatenated all four canonical text parts in manifest **57e0239447b2e86adc43b06b763200495d6f2ce0**. The result retains its BOM and exactly matches 657,070 UTF-8 bytes, 651,770 UTF-16 units, 5,373 split lines and SHA256
`1f3f741dc1c4cc5fe5092ee39df29897a33f31a6844612233695ca5f3efff3ac`.

Canonical line 4871 records the exact a349 attempt-1 native cache save. Canonical line 4888 is the actual production pack record: 99,700 files, 3,626,540,003 inner bytes and SHA256
`8b04e8333f142cb3a599e60df467916c39fa39697145d092243734da8aa1e38b`.
All seven candidate checkpoint literals match these actual records. The earlier line-1972 restore used the older 3457495a compatible-prefix key; that historical input is distinguished from the newly saved a349 progress.

## Gates retained

The source/branch/manifest conditions, native-cache-absent fallback, producer and artifact authentication, ZIP membership and checksum validation, inner archive checks, and unchanged common ci.py restorer invocation are preserved. Planner/lock checks, normal build and mandatory scoped fresh checks, controller references, concurrency, time/resource limits and the current-commit cache-save/package/upload tail are exact. No overlay onto an older prefix cache is introduced: the prefix is removed, and the portable fallback still runs only when native cache is absent.

No archive bytes were downloaded or independently rehashed. The outer values are returned artifact metadata; the inner values are the authenticated producer's logged pack record. The failed producer supplies reusable build progress only and reached no strict acceptance phase. No new fixture, source test, ref, shared workflow or action-status mutation was performed.
