# Independent geometry portable-producer authentication review

**PASS for the original producer binding and the documented manual-restore route. Actual portable archive bytes and its checkpoint marker remain pending verification by the hosted consumer. No proof acceptance is granted.**

This is a read-only review of the original producer and its published evidence. It does not review the new controller implementation, download the portable archive, run Lean/Lake, modify a cache, or change mathematical source.

## Exact original producer

The independently fetched [original run](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48519516565) is run **48519516565**, attempt **1**, job **149058269465**. It is a completed failed push on `validation/continuation-readout-geometry-6e96`, in the same source repository.

Its orchestration commit is `cd27057b6e64ab7b632ed7057a612cb6a896adb6`. The exact [workflow source](https://github.com/gexahedron/unit-vector-flows-lean/blob/cd27057b6e64ab7b632ed7057a612cb6a896adb6/.github/workflows/readout-geometry-reviewed-cache-6e96.yml) has SHA256 `3e00e4e405dcc61aec5bca3c7fd616c4837b45c4ef74ea00d5899ce33551718f`, Git blob `a40d799f669565a9fe8605e18aff69e0a16e4987`.

The workflow explicitly checks out and verifies proof commit `2eef71941f43a71bb70310dc7609e95ff9e8cac7`, tree `a83a246059dbe7ee8290ae34f77391323c7a0cf2`, whose parent is `823065e09d10b0251c770b0f399ce9424fd15f50`. The original job's checkout verification succeeded, and its original emitted plan identifies that same proof source.

All seven common controls were independently fetched at the original proof commit and matched their existing pins: `ci.py`, `local_ci.py`, `lean_gate.py`, the dependency manifest, toolchain, Lake configuration, and standard Lean CI workflow. In particular, `ci.py` remains SHA256 `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be`.

## Original packing and upload evidence

The complete original job log was independently fetched: **154,557 bytes**, SHA256 `f0f14ab71b5dd9f9eb36f916ca1da714b15847e5a42fa3ae0ca4284ce141144e`.

The actual pack output at **2026-12-10T10:34:55.8525817Z** records:

- Inner `checkpoint.tar.gz`: **3,147,134,477 bytes**, SHA256 `fa8f8c1590bf89260f211349a6c21748521779d56709e663caf4f5ee068a1a17`.
- **90,404** cache/progress inventory files. The stock packer adds `checkpoint.json` separately, so the corresponding complete tar inventory is expected to have **90,405** regular members.

The original upload log and independently fetched artifact API metadata agree on artifact **16394079939**, name `lean-checkpoint-1`, outer ZIP **3,147,134,835 bytes**, SHA256 `7aaaa327673c72dc3baf025a7eeca82beca9c5c51264998af4336218804ce914`. Its producer is the same run/repository/orchestration commit; it is currently unexpired. Packing and upload steps both succeeded after the failed build. These are observed original records, not predicted filenames or inferred cache keys.

I also independently rehashed the already-local small readable ZIP, artifact **16393759153**: **51,228 bytes**, SHA256 `abc017e55a53882ce7fc5778c51c34fe2b1f1aa0cdd1d4771b5b753d3f6b3f14`. Its exact index and summary copies matched the ZIP. The index reports the actual six producer environment fields; the summary reports failure and acceptance `none`. No archive download was performed during this review.

## Why the manual route is applicable

The original [build-cache documentation](https://github.com/gexahedron/unit-vector-flows-lean/blob/2eef71941f43a71bb70310dc7609e95ff9e8cac7/docs/build-cache.md), SHA256 `8c0a36414b9ef7318eab3f20785a619ff4c2765748c0188568eaabaf5104d7b0`, explicitly documents downloading a named checkpoint and restoring it with an expected SHA256. It separately requires trust in the producer: matching hashes alone do not authenticate an unknown source.

The stock `fetch` function additionally requires the producer workflow to be `.github/workflows/lean-ci.yml`. This original producer uses the reviewed custom geometry workflow, so it is **not eligible for that fetch command**, including with `--allow-pr`. That guard must remain unchanged. The documented direct restore route is available once this exact producer and the actual archive are independently authenticated; it does not require weakening the stock fetch or restore code.

The unchanged restore implementation checks schema and exact compiler/platform/configuration identity, inventory equality, duplicate members, canonical permitted paths, regular files and link rejection, unpacked-size limits, every member digest, destination conflicts, and symlink destinations. It stages and authenticates the complete archive before publishing cache/progress files. The separate wrapper must authenticate the actual producer/source marker first because stock restore does not itself compare those fields to this particular reviewed producer.

## Exact checkpoint marker expectations

The accompanying expectation JSON is **not an inspected or reconstructed checkpoint marker**. It specifies conditions the actual marker must later satisfy.

The proof/orchestration distinction is essential: `source_commit` must be **2eef719...**, while both `producer.GITHUB_SHA` and `producer.GITHUB_WORKFLOW_SHA` must be **cd27057...**. The other producer values must be the exact repository, run string `48519516565`, attempt string `1`, and event `push`. The original small readable index confirms this six-field producer tuple.

Require schema `jain-lean-checkpoint-v1`, acceptance `cache-and-progress-only`, exact original Linux/x86_64/Lean4.36 identity and locked configuration, and a `files_sha256` dictionary with 90,404 entries. Validate the actual ZIP, both expected outer members, pinned inner size/digest/checksum, and bounded regular marker before unchanged stock restore. The full stock member/path/hash/identity checks remain necessary. No actual marker bytes or file-inventory hashes are claimed reviewed here.

## Separate cache-miss run

The later run **48530196100/1**, job **149095308685**, orchestrator `a4d03e1f50b86201fc95da22fdb811ead7d459dd`, is separately a completed failure. Its original log is **58,054 bytes**, SHA256 `9c843c69b1d8fe9df10e6ce952dd3568a10ec166a1badb58057889ffafa799ad`.

At **11:59:05.4231624Z**, exact branch-cache restoration failed with the configured fail-on-cache-miss guard. The build/fresh checks, collector, cache save, pack and upload were skipped; the artifact API lists zero artifacts. This run supplies no new Lean diagnostic, fresh result, or proof acceptance. The reason the previously saved key was unavailable is not established by these records.

Any reused portable progress must still pass current Lake input checks, fresh owned-root checks, exhaustive audit, and independent actual-contract/evidence review. All mathematical source remains frozen.
