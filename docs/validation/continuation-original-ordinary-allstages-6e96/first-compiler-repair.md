# First all-stage compiler repair

This source-only checkpoint is a direct successor of `38e5f5c46981c656338067ebc9d457d6d75696a5`. It preserves all six public theorem statements, their original supplied charts and witnesses, the two-root contribution manifest, exhaustive audit/parser, and all compiler options.

## Original diagnostic

GitHub run [48640715273, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48640715273), orchestration `5823779398e21dbe4deef4ef86384b41cfbcd735`, job `149489193921`, failed its incremental compiler gate. The only owned-source diagnostics were the proposition-valued local-instance style warnings at lines 194 and 223 of `NativeOrdinaryOriginalDirectionalAllStages.lean`. Both sites used the same `IsEmpty` witness `hw.2.2 hFinal`.

The original incremental log is 81,924 bytes, SHA256 `90d1e8b1afc244b34def4e16b61502f409b2dae2ed9f7813a0858df0d36516d3`. The original readable artifact is `16462540883`, 33,922 bytes, ZIP SHA256 `3bf9c0b25496084bda7eb73ce40d6816505155b0bdf95f521251a4554024fb35`. All eleven ZIP members and its ten indexed files were independently rehashed locally. The original complete job log is retained locally at 240,090 bytes, SHA256 `f6aa03b8b88e2234c0e137e42151050915ffbeaec2c9494d509c3f677e4b0c77`; this note does not publish that log or the archive.

## Exact correction and limits

Each of the two warned declarations changes `letI : IsEmpty ... := hw.2.2 hFinal` to `let _ : IsEmpty ... := hw.2.2 hFinal`. No local class type, witness value, subsequent proof term, theorem header, import, audit, manifest, or option changes. Reversing these two literal edits reproduces the original source SHA256 `3af366156928b345b531d5bb5bd339ff73d870b94a20c535cb1a7741c1a6615a` byte for byte. The repaired source is 14,698 bytes, SHA256 `62a5c651b85dc4d87912eaed4f1f91c8b3a0127b4a04479a8b2cbeb5683df89b`.

The failed run did elaborate its incremental audit, but did not execute the required fresh replay. This checkpoint has not been compiled. It grants no proof acceptance; a separately reviewed controller must replay both roots freshly and preserve the original warnings-as-errors gate. The overall continuation breaking sliced-inverse action remains Open.
