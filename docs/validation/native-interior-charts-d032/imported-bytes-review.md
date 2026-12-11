# Imported-byte review for the D032 native interior charts run

This review concerns two inherited `metadata_only` skip clauses in the local cache driver. Both clauses have been removed from the future driver. Completed and active driver snapshots have not been edited.

## Exact historical input

The source qualification at `/workspace/library-files/jain-ba51-checkpoint-recovery/qualification.json` marks exactly 402 import rows across 402 modules as `metadata_only`; every row concerns the same official Lean file, `lib/lean/Init.ilean`. Its recorded SHA-256 is `d1ef48eba0e0c02a69d28f6f004167077a2a9f823b2c49cf0d667d2649f94b0e`. The older qualification explains that this editor metadata had been omitted from its read-only runtime.

The current runtime physically contains `/workspace/library-files/jain-0b33-runtime-wwot0pf9/toolchain/lib/lean/Init.ilean`, 1,643 bytes, with that exact SHA-256. Thus no D032 candidate depended on the missing-file skip: the actual file was checked and entered in the imported-byte expectations whenever a marked supplemental candidate was used.

## Recorded D032 runs

| Run | Marked supplemental candidates | Actual Init.ilean hash included | Qualification SHA-256 |
| --- | ---: | --- | --- |
| `1796831012238506705` | 0 | not required by that namespace | `50a8633ab908694ee18ae1910509cfee33ae373b2c9c438bb1abcc6dd0f6b2f1` |
| `1796832555398691812` | 0 | yes | `4682f0424b18f88b3c5249cfa1eac145165e0b094a6a100e4e9cc9f49174f81c` |
| `1796833235598429913` | 0 | yes | `2e4cbf789831b417e9551414bffed042138d17bf310bb2de14f72f4dfec2de1b` |
| `1796833567788326010` | 336 | yes | `a649f74806611abc04fb793e6d7379f586d12165e543cb7c8f3d83e25c049709` |
| `1796832808791326150` | 345 | yes | `00a3c63cbf1214b18772705fd6f386a8df453e11f45b4079bd197436cfa5ae83` |

Runs `1796831012238506705`, `1796832555398691812`, and `1796833235598429913` provide the fresh LocalDimension, StratumTransport, and OpenChart passes respectively. They use no historically marked supplemental project candidates. Run `1796833567788326010` is the active ClassOpen/StageClass closure run; its 336 marked supplemental inputs resolve to the physical Init.ilean file and are present in its immutable qualification. Run `1796832808791326150` is full-closure qualification only, with 345 marked candidates and the same exact current byte binding. It is not a compilation receipt.

## Future driver

Both missing-file skip clauses have been deleted. Every recorded imported artifact now must physically exist and have the expected SHA-256; incompatible candidates are rejected before namespace creation and their cached descendants are invalidated. This tightens the recipe without altering prior proof sources or receipt snapshots.

Future driver path: `tools/lean/native_interior_charts_check_d032.py`.
Future driver SHA-256: `5633a1b5b58182f79132cd8eb3cc50f9d9bfcb06e5e078d5b6e5c0198b0dc731`.

The paired task driver `/home/agent/jain-d032/compile_current.py` is byte-identical. Python syntax compilation succeeded. No mathematical source changed.

Historical qualification SHA-256: `4cfff95d1fc8e603bc2c34dd63cda748d38754220788bbcb288a68ef5b9f84a7`.

This review is evidence provenance only and does not establish blueprint acceptance or completion of all 18 implementation roots.
