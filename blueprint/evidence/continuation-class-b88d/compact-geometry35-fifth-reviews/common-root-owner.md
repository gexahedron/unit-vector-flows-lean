# Geometry184: common original compact root clock repair

Status: source-only candidate; independent review and actual compiler rerun remain required.

Module: `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCommonRootJunction`.
Executed blob `4e7b24e6f06c01a06149de7f2a6aa2f58e78ca87` → candidate `f7bb987089b99b4117284878ba995572e0d5c442`.
Candidate SHA256: `3873196d1d3266fa8a4abea0ea9b5e16138f97a017c7ab0a7fae2cdd260c57cf`; fetched-back content is exact.

## Complete diagnostic binding

I read the complete source and owned error block of `2455f1b3e06c72d5ce38e641c94ab0a7ddd75ce4`, raw lines 2475–2540, from source `18428592dce8e745d7cc82f223380221c4226058`, run **48787739398**, job **149992392213**. The raw SHA256 is `ffea9495b6e1c88de6228abc719849208f1db6097c46cd187281ee2a850e7671`.

The three primary mismatches at source lines 160, 176 and 192 are identical in cause. The supplied exterior hypothesis has the original centre/scale at `ψ (ν (τ n))`; the expected branch hypothesis retains the centre/scale of `Aψ` at `ν (τ n)`. The later guard message is the resulting `sorryAx` cascade. No strict driver ran.

## Minimal repair and exact primary readback

The existing local definition is `Aψ := A.refineOriginal ψ hψ`. The repair adds only `Aψ` to each of the three existing exterior `simp only` lists. Their already-present refiner definitions and `Function.comp_apply` then expose the same original indexed fields. The signed-boundary, interior-root and boundary-sphere branches receive the same adjustment.

I fetched and read both primaries at the executed source:

- `CompactOriginalPackingRefinement.lean`, blob `f7ec3db38deb81435a189c06f169347abc8a186a`: the refined actual packing's packing field is literally `A.packing.refineOriginal ψ hψ`; the same root data and maximality witness are retained.
- `FrozenPayloadGapRebaseAppend.lean`, blob `bd43cb50d777cd3708105cdd2a91c2da53c9069f`: `PhysicalAffinePacking.refineOriginal` composes subsequence, centres and scales with the supplied selector and retains the original domains, attachments and maps.

No geometric inference or fresh selection is added.

## Preservation

There are exactly three unique-site insertions. Applying the exact replacement and its inverse reproduces the entire candidate and executed source respectively. The complete public header is byte-identical, SHA256 `707794187a5254bd22abe90fe4d024c546c914d8d1e7ef038c389ae38d620a45`, as is the whole enclosing prefix through the proof introduction. All imports, options, namespace text, axiom guards and every other source byte are unchanged. This module has one public theorem and no material definitions.

The supplied initial selector, original forest, root and terminal payload labels, strip maps, filled target, all-root nearest family, full growing cuts and every later strict-probe quantifier remain unchanged. There is no new assumption, narrowed result, admission, linter suppression, local build, extra fixture, ref mutation or compiler-acceptance claim.

Machine evidence: `c2df8d0d3e2b7e2d2b26dc02345690f6ea59783d`.
