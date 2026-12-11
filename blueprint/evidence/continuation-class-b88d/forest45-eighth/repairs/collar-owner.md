# Forest a349: bounded CoefficientCollarClassTransport repair

Status: source-only repair candidate; no retry compilation or strict acceptance is claimed.

## Executed source and diagnosis

The authoritative executed source is `cfd1bbedd73364d582b5211669183b9f4f3603e7`, SHA-256 `97bc8dd7cdb49362f53d021fec9e07bc521ab1f0ca98ef31b6ca4605eddff6b3`, 23788 UTF-8 bytes. The earlier assignment's `64b` was a transcription error; the complete diagnostic and inventory agree on `64d`.

Execution: source `a3492f0be0d14dac68662aea4504881d12eef43b`, run 48766651866, job 149919965743. Complete primary packet `8027ceaf02e696bdd6075361fa228a7465764601`; exact owner context SHA-256 `f96d85a4dfbc9990e733c30b9a731b1f6ec3d52634dc118de6a12c370aaf326b`. Canonical raw manifest is `57e0239447b2e86adc43b06b763200495d6f2ce0`, raw SHA-256 `1f3f741dc1c4cc5fe5092ee39df29897a33f31a6844612233695ca5f3efff3ac`.

The full owner block reports upper-square normalization at161, an unused private Fact at224, overextended point equality at326, a coefficient-view metavariable in the iff header at379, and the resulting missing theorem print at474. The normal build failed; the strict phase/auditor was not reached. The separate reserve audit patch is unrelated to this diagnosis.

## Candidate

Source: `3b592afd46d4719e4cf2101547def173272d05cc`  
SHA-256: `2d46d74e6c096a9e196573a28fcb390dd48bb8e90e4f4b99317e0b4a2e614801`  
Size: 23909 UTF-8 bytes, 479 nontrailing source lines.

Machine review: `6987df8b8a30f046a16ccde999d66c8a4a0d07f9`. It records the four exact reversible substitutions, all six complete public header hashes, the three complete material hashes, primary source identities and unchanged controls.

## Exact four repairs

1. At the upper endpoint, add `actualCollaredSquare` to the existing `simpa only [hOne]` list. The defining primary `NativeContinuationEndpointActualSewing.lean`, blob `3ed016404a009205b6d248d89b438ae6eec991ce`, defines this square as precisely the same `collaredSquare` with the original two profile continuity proofs. This exposes the target wrapper while keeping the existing endpoint equality.

2. Omit only the reported unused `[Fact (R < 1 / 8)]` for private `actualLowerCoefficientSubset`. Its stated subset proposition and proof body are unchanged. No linter suppression is introduced; all public section inputs remain in place.

3. Replace recursive `ext q` by `apply ContinuousMap.ext; intro q`. The old tactic descended into the target product's first coordinate, whereas the existing slice lemma proves equality of the entire target point. `squareHomotopyEnd` in `SignedSquareEndCorrection.lean`, blob `8054680ac3ccc76def148b1f6d0243188b4384af`, is the literal composition evaluating the homotopy at `(q.1, e, q.2)`. The same full-point slice theorem now applies at the intended extensionality level.

4. In the iff statement alone, supply `(low := Low)` to both `coefficientView` calls. This fixes the lower target label already returned by the unchanged subset helper. `ContinuationMovingCoefficientLabels/NativeView.lean`, blob `e84f3ec294998e1c4ac69a5da8da4b9b4391a7a4`, exposes exactly that implicit `low` parameter and constructs the same map/chords/equation/energy with a widened lower label. The intended proposition is unchanged; this one header's source bytes are explicitly changed, not claimed identical. Its full new header hash is `c4329b1caec5d90d4f8ad9315dbcd6f4a0c93812bce7545a10e7b4fd4fc99710`.

Additional directly read primaries are `ActualTransverseCorrection.lean` / `72a6fef47467186f674404b72e0d88c0a4f46ac7`, `NativeContinuationBoundaryCollarSewing.lean` / `e53e1a55b84a7e2fa69c1011e50cda9fe0d7d64d`, and `NativeContinuationBoundaryCollarCore.lean` / `ad40a3f977d63c0c9708f50cdea28022b90bb640`, all fetched at the executed a349 source.

## Preserved scope and limits

Five of the six public declaration headers are byte-identical; the iff header has only the explicit existing-label annotations above. All THREE material declarations are byte-identical: public `actualCoefficientCollarEndCorrection` and private `collarShrinkParameter` / `nativeCollarShrink`. This corrects an early message's mistaken count of four.

Both end corrections retain their exact maps, parameters and right-minus-left signs. The subtraction and finite-chain telescoping headers and proofs are unchanged. Full original paths, data and uniform clock quantifiers are retained. No desired-state, conservation, image or limit premise is added and no result is weakened.

Imports, options, heartbeat bound, five axiom-print commands, public names/kinds and every other byte are unchanged. Exact forward substitution and inverse equality pass for the whole file. Current header/material metadata was read from historical9dcc plus bounded0108, including its prior complete-header correction; nested named arguments were not truncated.

The candidate and evidence are immutable blobs only. No source/ref/workflow/blueprint mutation or expanded inventory publication occurred. Paper has been asked to perform the independent source review; actual compilation remains the next gate.
