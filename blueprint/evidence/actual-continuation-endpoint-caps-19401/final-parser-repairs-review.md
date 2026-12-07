# Independent final mathematical review of parser repairs

## Verdict and review boundary

**Accepted.** The two changes since published commit
`bdc758425d14196a8aa2af1b59b14a7da60db06c` (tree
`f86896474afacebe1733b9e051bbb840c11c4e7b`) repair parsing of existing
applications and projections. They do not alter any mathematical conclusion,
hypothesis, parameter, quantifier, selected witness or geometric
construction. The independent mathematical acceptance of both original
actions therefore remains in force with exactly the original Conditional
scope described below.

The reviewer inspected the complete diff of all thirteen owned Lean modules
against that published commit, read the two changed applications and their
unchanged target API, checked that the area-application file is identical
after removal of whitespace, and recomputed every source hash in the final
map below. The local `HEAD` at review time was the published baseline; this
report binds the reviewed working source by its exact hashes, independently
of any subsequent publication commit. No proof source or graph metadata was
edited during this review.

After the source review, the same source was published as commit
`ef9e339665dee67d3ce70daf437f0691c383873d`, tree
`9f4475fd1ce664d23a1d5672e54a22511a488858`, with parent
`bdc758425d14196a8aa2af1b59b14a7da60db06c`. The reviewer independently read
each of the thirteen source blobs from that exact published commit and
verified that all thirteen hashes equal the final source map below. The
local `HEAD` also equals this published commit. This supplies a published
source binding for the complete final mathematical acceptance; it does not
replace the separate executable-artifact binding.

The root reports that all eleven implementation modules have now passed
strict Lean compilation. The area audit is still running at this review
checkpoint. This report is mathematical source acceptance, not independent
verification of compiler logs, audit outputs or final artifact provenance.
Those evidence gates remain the responsibility of their designated review.

## Inspected repairs

### Explicit application of the existing chain-area theorem

In `NativeContinuationEndpointActualArea.lean`, two proof endings previously
used a dot application split immediately after the receiver's trailing dot:

```lean
exact (caps.cappedWindow W hLower hUpper hSewn k).
  integrationIntCochain_ambientChain_sub_window (σ)
```

The repaired ordinary proof explicitly applies the same theorem:

```lean
exact SmoothCappedWindow.integrationIntCochain_ambientChain_sub_window
  (caps.cappedWindow W hLower hUpper hSewn k) (σ)
```

The relative proof makes the identical repair while retaining its existing
`hPhysicalClock` argument. The reviewer checked the API in
`NativeContinuationEndpointActualChainArea.lean`: the first explicit
argument is precisely `C : SmoothCappedWindow I L`, and the next is
`σ : SmoothForm I M ℝ 2`. The result integrates that same `C.ambientChain`,
subtracts that same `C.window` integral, and returns the difference of the
integrals of `C.negative` and `C.positive`. Consequently, the prefix
applications use exactly the intended receiver, form and theorem.

Both `chain_area_correction` theorem statements are byte-for-byte unchanged,
as are the definitions, hypotheses, other statements and all remaining
proof steps in the file. The same finite physical-strip-plus-collar area is
still replaced using `integral_nativeArea_actualSewnWindow` before applying
the unchanged chain-integration identity. Neither proof substitutes another
cap, window, cut or chain.

| Checkpoint | SHA256 of `NativeContinuationEndpointActualArea.lean` |
| --- | --- |
| Published baseline | `8e0e0080c03d206689be021361fd0bb358b5317db2364a2e068babd869b0afe5` |
| Reviewed final source | `0b302cb3088085a8ab2e7d9b3d879a14222f7e0658105f44c972dec58d460373` |

### Joined projections in the final relative application

In `NativeContinuationEndpointActualAreaApplication.lean`, exactly three
occurrences of a line break and indentation between the receiver's dot and
`ambientChain` have been removed. They occur in the conclusion of
`selectedRelativeContinuation_endpointCorrection_of_originalPacketWeight`:
the exact correction identity, convergence of the correction to zero, and
the eventual absolute-error estimate.

All three now spell the existing projection on one line:

```lean
(caps.cappedWindow WB hPhysicalClock (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn k).ambientChain
```

The source before and after the repair is identical after removal of
whitespace. In particular, the receiver and every argument are identical,
and the projection is still `ambientChain`. The declaration's mathematical
statement and its proof are unchanged. No binder or logical connective has
changed; no assumption has been added; no conclusion has been removed or
weakened.

| Checkpoint | SHA256 of `NativeContinuationEndpointActualAreaApplication.lean` |
| --- | --- |
| Published baseline | `aebc2effa4a04e5002bf542019955ca16f371763d7f423e0d434bcd547f2603e` |
| Reviewed final source | `e1f997b9b282941d26006a86dde425d58131851aa076b53dd29ff24b8805e6f0` |

## Final source map

All files below are in `JainFirst/Pairwise/`. These are independently
recomputed SHA256 hashes of all eleven implementation modules and both
audit roots. Except for the two parser repairs above, the files are
byte-for-byte identical to their published `bdc758425d14196a8aa2af1b59b14a7da60db06c`
versions. Including audit hashes binds the source map; it does not replace
the independent audit-equivalence and executable-evidence reviews.

| Source file | SHA256 |
| --- | --- |
| `NativeContinuationEndpointRelativeCaps.lean` | `fbce15eb46d9aef74ffbb6f23ceda8a86b7b072a64f60854d1297c8a09f996e4` |
| `NativeContinuationEndpointRelativeSewn.lean` | `c9ac7ae4f10413c51841f6a340a4889580ef2966f693df764dbbe43b7432999e` |
| `NativeContinuationEndpointActualSewing.lean` | `b3e2c660a7d08a87182489d6ccc4945cf8eeb68d35f1a95ff0d278ca2e0ee64d` |
| `NativeContinuationEndpointActualCaps.lean` | `6ad40ea6972b3faca4d32c4290c2bab1b78c330ce3185ef0b101b8bc2f9826f1` |
| `NativeContinuationEndpointActualChain.lean` | `1f658d81ff374e724c7e89a08584f49ba1724a22482daa239defe1587bd975e5` |
| `NativeContinuationEndpointActualChainApplication.lean` | `680094f3f4f61ca41884d25d2a4b987e5c8030f3972b662473065496506cfcab` |
| `NativeContinuationEndpointRelativeApplication.lean` | `eabda85ed448a292226a1f51fd6a476a9e4bf6fdd20f37af5cb1e3c84cbb0c48` |
| `NativeContinuationEndpointActualChainArea.lean` | `ccaecb1ff6f2795cfde26b220a0b17817aee3519eb708b2feddaa6bc34905e00` |
| `NativeContinuationEndpointActualWindowArea.lean` | `f0a21da063df140ca4d0ff0d3872439926c7a716f1026fea50e05878c92b05c5` |
| `NativeContinuationEndpointActualArea.lean` | `0b302cb3088085a8ab2e7d9b3d879a14222f7e0658105f44c972dec58d460373` |
| `NativeContinuationEndpointActualAreaApplication.lean` | `e1f997b9b282941d26006a86dde425d58131851aa076b53dd29ff24b8805e6f0` |
| `NativeContinuationEndpointActualAudit.lean` | `f0834bd4047a68b2913e2ae216d66db881621bd4ad988c03a7da0f13c98df87c` |
| `NativeContinuationEndpointActualAreaAudit.lean` | `ad9a2cb7f7b06cbc16d8504ee601dbedcf4329e5615de591290f8e3a3d03d46a` |

## Original-contract acceptance retained

The construction and numerical area argument were reviewed in
[source-review.md](source-review.md) and
[area-contract-review.md](area-contract-review.md). The sequence of later
elaboration repairs is recorded in
[compiler-repairs-review.md](compiler-repairs-review.md),
[final-source-repairs-review.md](final-source-repairs-review.md),
[last-compiler-repairs-review.md](last-compiler-repairs-review.md),
[final-notation-area-review.md](final-notation-area-review.md), and
[scalar-derivative-review.md](scalar-derivative-review.md). Those historical
reports and source bindings remain intact. This bounded review does not
reopen their already accepted mathematics; it verifies that the final
parser repairs preserve it.

For `cylindrical-continuation-energy--endpoint-caps`, the same actual
full-product continuation strip still supplies the smooth finite window,
actual collared-square readbacks, cap maps, full-path seams, continuous
labelled sides, and explicit smooth ambient chain with its stated boundary.
The unchanged original action merits **Conditional** after the remaining
evidence gates, on the original selected-data application through
`cylindrical-continuation-energy--fixed-boundary-collar`. Its other original
input, `cylindrical-test-curves--member-chords-finite`, is preserved. The
unresolved selected-data route is not removed or silently treated as a
proved input by this source review.

For `cylindrical-continuation-energy--endpoint-area-bound`, the same caps and
the same canonical chain still have the exact correction
`negativeSewnArea - positiveSewnArea` relative to the original finite
physical strip plus its actual collar. The convergence to zero and eventual
bound by every positive allowance still apply to the same retained family.
This original action merits **Conditional** after the remaining evidence
gates, on the original selected-data application of `endpoint-caps`. Its
other original input, `cylindrical-window`, is preserved.

Both recommendations retain the original datum, positive packet weight,
full endpoint paths, selected comparison families and base parameters,
charts, caps and cuts. In particular, the relative theorem continues to
quantify over every nonnegative neck and both independent relative
parameters for the literal translated-data family. Charts are still chosen
before the allowance and these family parameters. The eventual threshold
may depend on the strip and family member; the parser repair adds no uniform
decay threshold. No new integrability, regularity, smooth-label-lifting,
homotopy or class-identification premise has been introduced.

Whole-strip class identity, cut invariance, invariant
`PolygonClass.areaEvaluation` identification and the full continuation
energy argument remain separate claims. Neither original action is counted
as unconditional by this review. No manuscript correction is required by
the final repairs. Subject to the remaining independent executable and
artifact gates, there is no outstanding mathematical-source objection to
the two original actions at the exact final hashes recorded above.
