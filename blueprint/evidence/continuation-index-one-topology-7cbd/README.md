# Original continuation index-one topology adapter

This one-action contribution supports `continuation-maps--one-dimensional-compactification`. It proves openness and local real coordinates for the exact existing `HasRetainedIndexOneMap` subtype, preserving its original chart and actual derivative. It does not construct recovery collars, extraction, or the full compactification.

The full compactification application and unchanged input map are in `mathematical-contract.md`. No blueprint action is marked Proved by this source patch.

Validation uses unchanged `tools/lean/ci.py` and `lean_gate.py`, an explicit one-action manifest, fresh implementation/audit roots and exhaustive originating-declaration/public-type/recursive-axiom audit. The workflow adds this exact topic branch to the existing pinned checkpoint restore condition; it does not change mathematical acceptance gates.

Reviewed checkpoint: run `48491437790`, attempt 1, source `206143bd1b3f29489196de7ed6fd1befb40ff8f9`, artifact `16380563896`, 3,730,918,717-byte ZIP with SHA-256 `3a9f7166e4b743a9730fd8912fd6a44dcd27e3d8cbead19d486675e2578bda70`. The authenticated run concluded success. Its toolchain, Lake lock and build drivers are identical to the topic base `844de0b8beaa113bbe1dacbf871737da4f50b42b`.

The required 1,050-module project source closure is covered by the checkpoint producer's 3,231-module closure except `NativeCurveLocalFullness` and four new `ContinuationLocalFullness` modules. The latter four are the only changed dependencies. This source-closure comparison is a planning check, not artifact admission; Lake and the unchanged checkpoint restorer remain responsible for actual compatibility.

Fresh compiler and audit results, and independent original-contract review, are still required before acceptance.
