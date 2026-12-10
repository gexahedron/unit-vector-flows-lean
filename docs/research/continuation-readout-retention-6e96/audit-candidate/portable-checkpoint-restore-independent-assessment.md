# Independent assessment of the documented portable checkpoint route

**Result: the documented unchanged `restore` interface can be used after explicit authentication of the known custom producer and its artifact. This is an interface and repository-instruction review, not acceptance of any checkpoint, new workflow, imported artifact, or proof.**

The geometry retry `48530196100` encountered an exact Actions-cache miss before compilation. This review asks whether the repository requires rebuilding from the standard seed or permits the existing portable-checkpoint restoration interface for the previously reviewed custom producer.

## Pinned instructions and implementation

I read the following complete files at `823065e09d10b0251c770b0f399ce9424fd15f50` and verified that their bytes are unchanged at `d9f78364c73ef0cad30deb0d00dab165621400d4`:

| File | SHA256 |
| --- | --- |
| [AGENTS.md](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/AGENTS.md) | `403ef4f2862ac2d094e7c4c25f04362bfad9e77d5cf5fd17ffbbfd17b814defc` |
| [docs/build-cache.md](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/docs/build-cache.md) | `8c0a36414b9ef7318eab3f20785a619ff4c2765748c0188568eaabaf5104d7b0` |
| [tools/lean/ci.py](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/tools/lean/ci.py) | `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be` |

AGENTS requires the common tooling, an isolated checkout, a compatible project baseline before a large dependency rebuild, preservation of useful failed-run progress, and the existing fresh/audit/independent-review gates. It does not impose a standard-workflow-only restriction on the separately documented archive-restoration interface.

The build-cache documentation preserves existing branch-specific validation recipes and explicitly documents downloading the named checkpoint artifact, extracting its checkpoint archive, and calling the common `restore` command with the expected archive SHA256. It also says that hashes do not establish trust in an unknown producer. Hosted controllers use unchanged `ci.py`; local builds use `local_ci.py` so they retain the shared-cache selection and private-state behavior.

## Distinct producer-authentication boundary

The `fetch` command intentionally accepts only the standard `.github/workflows/lean-ci.yml` producer path. Its `--allow-pr` flag changes the allowed event/branch trust condition; it does not relax the workflow-path requirement. Keep that check unchanged. A custom producer should not be passed to `fetch` with the expectation that this flag authorizes it.

The separately documented `restore` command consumes an already obtained archive. Its implementation intentionally leaves producer trust to the caller. In particular, it does not authenticate the archive metadata's `source_commit` or `producer` fields. Those fields must therefore be checked before restoration when adopting a known custom workflow's artifact.

For the proposed hosted recovery, a separately reviewed preflight must bind:

- The expected repository, run, attempt, event, producer commit, branch, and custom workflow path, together with the exact reviewed workflow content hash.
- The intended proof-source commit and unchanged controller/toolchain/package-configuration pins. The checked-out proof source and the workflow producer are separate identities.
- The chosen artifact ID, exact artifact name and run association, its API size/digest, and the actual downloaded ZIP bytes.
- The exact expected ZIP member names, the checkpoint archive's SHA256, and the checksum member's binding to that archive.
- The inner `checkpoint.json` source and producer fields to the same independently checked proof source, producer, run, attempt, repository, and event.

These conditions establish the producer trust that `restore` does not establish itself. They must use actual immutable API/source/artifact evidence; an artifact name, cache-key string, or self-reported checkpoint metadata alone is insufficient.

## What unchanged restore checks

The current `restore` implementation verifies the supplied tar checksum, then compares its exact runtime identity with the consumer: compiler bytes/version, Lake version, platform, architecture, and the three locked configuration hashes. Source commits intentionally do not partition the incremental cache; current source/import compatibility remains Lake's responsibility.

Before changing the destination, it checks the exact archive member inventory, duplicate members, the unpacked-size limit, metadata shape and size, canonical relative paths, and the permitted compatible-cache/progress prefixes. It rejects links and other nonregular members, authenticates every staged member's bytes, rejects destination links, and rejects conflicting existing destination contents. It then publishes authenticated staged files through the existing implementation.

This interface restores cache and historical progress only. It does not copy mathematical source files, alter action status, rewrite the producer's failed receipts, or certify that the imported binaries are correct. A matching ABI and file hash are transport checks.

## Required consumer behavior

After restoration, the frozen consumer still runs the unchanged current-source planner and Lake recipe computation. The eleven current owned roots, including their actual-origin audit, remain subject to the existing fresh gate and independent full-contract/evidence review. Historical owned outputs must not substitute for those fresh outputs. The consumer must preserve the donor's actual failed/successful status and identify the original remaining failing root.

The documented route therefore permits reuse of the compatible portable dependency checkpoint after the explicit authentication above. It does not require discarding that progress merely because an exact branch cache is unavailable. This conclusion does not approve unreviewed workflow bytes or any hypothetical artifact and does not relax `fetch`, `restore`, recipe admission, fresh checks, or mathematical acceptance.

No checkpoint was downloaded or restored during this review. No compiler, source/controller edit, workflow change, or CI dispatch was performed. No previously blocked local binary or maintenance payload is part of this report.
