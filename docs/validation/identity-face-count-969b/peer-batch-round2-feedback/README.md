# External round 2: matching retained-comparison diagnostics

This record uses only diagnostics from [run 48567373167, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48567373167), job 149227466300, round 2. The initial workflow/helper commit is `d3f10a9b12f9b9e7b6347babf1a33c2dfcab2519`; the round data commit is `0e74b68fcf6fd0afe0eea43db4151284ee3da154`; its immutable proof source is `3e28ae2682eea44da09b49ae79a5f8bef5114c64`.

## Why this diagnostic applies

All 44 other module source maps, the contribution scope, common configuration/controller pins, and compiler identity match our immutable source `e3587bdf66c6e903ea6a0eee55de32e0f2fbb2e0`. The failing `RetainedComparison` file is exactly Git blob `f095c103baa00dc50320d76249f90a1dab034b9d` in both sources. Its external committed text was fetched by immutable commit and byte-compared with our source independently of the reported map.

Their `ExactConjugacy` differs: external blob `fdbd4c8dec65f9d2983c79a817f188cf7aaa5e8f`, ours `8cc86b5b7b3cc371c5493fb596ff6489617b1b4d`. Their version passed its incremental check, exposing three lexical projection errors in the unchanged retained-comparison file: `«v».map` at line 218, and `«v».Nonstationary` at lines 246 and 255. The complete failure log is included.

`NativeCount` remained blocked. The full fresh contribution check and exhaustive Audit did not run. This changing-source batch controller has not received independent acceptance here, and its different Exact source prevents treating the run as our exact-source validation. The record supports a narrow source repair only; our repaired immutable source must pass the approved unchanged checker and subsequent independent review.

## Receipt

Artifact `16417311030` is 250,985 bytes with SHA256 `24424055a5a62acd995a847fc9f3f88ed961a94a6e802a111c0a47127e45aeb2`. ZIP size, digest, member paths and CRCs were checked. The guard's source maps match the included round control; control and guard hashes match the round binding/result records; the complete retained-comparison log hash matches the guard. `transport.json` records those exact pins and the source comparison. No external run, controller, source, status, or claim was modified.
