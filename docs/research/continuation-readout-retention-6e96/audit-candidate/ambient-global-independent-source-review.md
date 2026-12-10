# Independent source review of the global ambient residual estimate

**PASS for source mathematics and the inspected production API applications. UNCOMPILED: no compiler, fresh audit or kernel acceptance is claimed.**

The reviewed source is [AmbientGlobal.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/3b38d74b45a46633d61a9f28bf234f1d97f017cd/docs/research/continuation-readout-retention-6e96/ambient-global-residual-candidate/JainFirst/Unconditional/ContinuationPreglueResidual/AmbientGlobal.lean), at immutable commit `3b38d74b45a46633d61a9f28bf234f1d97f017cd`. Its SHA256 is `4055a50f89889f691dbbe7f19d5d23ce6f6230fb64488182b7c54197fcabeafa`, Git blob `5df8930a97e4c5a4d92a0907dad695df73b812cf`, with 8,232 UTF-8 bytes and 155 LF-terminated physical lines.

I read the complete source, README and source provenance. The source has two explicit public theorems, `exists_negative_ambient_residual_global_exp` and `exists_positive_ambient_residual_global_exp`, in `JainFirst.Unconditional.ContinuationPreglueResidual`. It introduces no definition, structure, new choice object or explicit private helper.

## The estimate concerns the literal original residual

The quantity bounded is the norm of the actual manifold derivative of the fixed smooth embedding, evaluated at the original negative or positive preglue, applied to its actual `continuationNativeResidual K`. The continuation datum K, full Hamiltonian chord, original chord-flow coordinates, ordinary and continuation components, embedding and preglue formula all remain the same.

The input `EndpointRateSupplier P L₀ L₁ δ`, original full exact collar and original good-preglue certificate are explicit. The theorem does not assume a desired coefficient defect, global residual zero, auxiliary solution or alternative chart.

For each sign, `negative_matchedEndJets` or `positive_matchedEndJets` supplies one positive rate strictly greater than the original δ. Both component estimates are converted through `coordinate_endJets` at that same rate. Replacing their two positive constants by their sum is legitimate and gives the common coefficient required by the existing compact-window theorem. The sign-dependent absolute-value rewrites agree with the corresponding atTop and atBot tails.

The original `exists_negative_ambient_residual_exp` and `exists_positive_ambient_residual_exp` theorems then supply a positive ambient constant and the half-neck exponent `exp (-(rate * (R / 2)))`. The new source does not divide the rate, change δ or place the constant after the neck quantifier.

## Extending from the actual splice window

The final proof intersects the existing eventual estimate with `R ≥ R₀`, where R₀ is the threshold of the original good-preglue certificate. It then splits each open-strip point by the exact existing window:

- Negative direction: `|z.1 + R / 2| ≤ 1`.
- Positive direction: `|z.1 - R / 2| ≤ 1`.

Inside the window, the original ambient estimate applies directly. In its strict complement, `lt_of_not_ge hWindow` has precisely the orientation required by the actual `off_splice` field of `hgood.at_length R hR`. That production field proves the original continuation residual equals zero at this point. The manifold derivative is a continuous linear map, so applying it to zero and taking its norm gives zero. Positivity of the constant and exponential completes the bound.

This extends only the actual residual estimate. No finite-window coefficient identity, fibre identity, frame identity or boundary statement is extrapolated.

## Exact API bindings

The following complete production bytes were independently read from immutable `823065e09d10b0251c770b0f399ce9424fd15f50` and rehashed:

| Repository path | SHA256 |
| --- | --- |
| JainFirst/Unconditional/ContinuationPreglueResidual/Compact.lean | `75230c719701152b30d86e8c45857ed3abb2efab15b2b03fba67a2afea222497` |
| JainFirst/Unconditional/ContinuationPreglueResidual/CoordinateJets.lean | `9ef4dc957964e6c9efb5e7d45ad25d0ff3a711bd2b0457d8bc8009badb868d39` |
| JainFirst/Unconditional/ContinuationPreglueResidual/EndJets.lean | `c8a58ad18132973a2a678137fad0df31b5eec81e3cc32e399bcba6a150dc4bf3` |
| JainFirst/Unconditional/ContinuationBreakingPreglue/Main.lean | `a46506114bff6039acdacbc66171f666ef42318f1476d8f2ff4fd77467a327a2` |

The inspected theorem signatures match the original argument order, sign-specific tails, source smoothness, window predicates and actual ambient quantity. The input typeclass specializations are explicit. I found no concrete source/API blocker in these applications.

## Limits

The conclusion is an unweighted ambient residual norm bound on the entire open strip, with one rate and one constant chosen before the eventual neck length. It does not itself prove weighted operator decay, frame-reader bounds, covariance, boundary-compatible frame maps, completed equivalences or a sliced inverse. Such later applications must retain the literal witnesses and account for their own weight and operator factors.

The file remains outside the current five-owner `OrdinaryComparisonAudit` candidate. No production source, manifest, controller or cache was changed, and no compiler was started for this review. The source still requires its own exact-source elaboration and exhaustive actual-contract audit before acceptance; the larger action remains Open.
