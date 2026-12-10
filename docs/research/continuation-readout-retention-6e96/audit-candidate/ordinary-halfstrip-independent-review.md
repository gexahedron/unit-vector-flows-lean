# Independent review: ambient comparison on the complete ordinary half-strip

**Result: PASS for the complete source, mathematical and inspected-API review. UNCOMPILED; no kernel or executable-audit acceptance is claimed.**

## Immutable source and scope

Reviewed checkpoint `bbe0b97750423e88a60dad264ec502c2fdb31124`, tree `b026b145aebda538950e0ad4ff05d5b5fb8c1251`, direct parent `b30d10143d66139d37ee53b07e0e9b0f11ef7eb5`. Its exact delta is three research-document additions only.

The complete owner is `docs/research/continuation-readout-retention-6e96/ordinary-halfstrip-candidate/JainFirst/Unconditional/ContinuationPreglueResidual/AmbientOrdinaryHalfStrip.lean`: 203 lines, 9,691 UTF-8 bytes, SHA256 `4287ed88092a1357582a10db68f595236090ea77e75ca33465426307c17a5bec`, Git blob `8967355eb5f2b449e7b11ca53f627d7d7b40a60a`. I independently fetched its immutable public bytes, read both theorems and both private helpers in full, and checked the published README/provenance.

## Exact quantifiers and estimates

Each signed theorem obtains a positive rate above the original weight and one positive constant from the existing growing-overlap theorem. It returns those same witnesses. One common eventual neck-length statement gives both:

- the value estimate on the whole closed strip in the ordinary half-strip;
- the value plus norm of the complete Fréchet derivative on the corresponding open strip.

The regions are exactly `s ≤ -R/4` for the negative breaking and `R/4 ≤ s` for the positive breaking. The bound is `B * exp (-(rate * (R/4)))`. The original smooth embedding, chord-flow coordinates, continuation and ordinary components, original endpoint-rate supplier, exact collar and source shifts `+R` or `-R` are retained. There is no new positivity premise on the original weight, no new decay assumption, and no choice of chart, frame or recovery.

The eventual threshold is intersected with `R ≥ R₀` and `R ≥ 4`. This does not change the previously chosen rate or constant, and the conjunction uses the very same neck threshold for both conclusions.

## Complete half-strip coverage and derivative germs

On `|s + R/2| ≤ R/4`, respectively `|s - R/2| ≤ R/4`, the original growing-overlap first-jet bound is used directly.

In the negative half-strip, failure of the overlap condition forces `s < -3R/4`. With `R ≥ 4`, this gives the strict inequality `s < -R/2 - 1`. The positive case similarly gives `s > 3R/4 ≥ R/2 + 1`, with a strict final inequality inherited from `s > 3R/4`.

The proof intersects the open strip with the strict longitudinal inequality to obtain a neighborhood of the actual source point. On that neighborhood, the original preglue certificate's `beyond` field identifies the actual preglue with the literal shifted ordinary component. The ambient difference is therefore eventually equal to the zero function at the point. Both its value and its full derivative are replaced using this same germ. The proof does not infer a derivative identity from equality at a single point, and it does not require a zero residual on the transition region.

I checked the production negative and positive `BreakingPreglueAtLength.beyond` fields and `BreakingPreglueAt.at_length` arguments against immutable source. Their inequality orientations, closed-strip membership and literal translations agree with both new calls. The nonnegative bound on the zero branch follows from the same positive B and the exponential.

## Closed-strip values

For a fixed longitudinal coordinate satisfying the half-strip condition, the literal ambient difference is continuous as a function of the transverse coordinate. The norm inequality on `(0,1)` extends to its closure `[0,1]` through `le_on_closure`. The half-strip constraint depends only on the unchanged longitudinal coordinate; it needs no extra openness or perturbation argument.

Both continuity helpers are byte-identical to the pinned `AmbientOrdinaryGrowingBoundary` helpers after substituting only their names. The actual preglue is a continuous map on the compactified square, and composition with the original embedding and the fixed source translation supplies the stated continuity.

This proves values at both traces with the same rate, constant and eventual threshold. It does not assert a derivative trace or boundary-plane identity.

## Cutoff integration and limits

The independently reviewed negative ordinary guard has closed support at or left of `-17R/64`; its reflected positive guard has closed support at or right of `17R/64`. For positive R these sets are contained in the two half-strips proved here. Thus the estimate covers the complete ordinary guard support, including the part beyond the growing overlap.

The theorem is still an ambient value/first-derivative estimate. Subsequent attachment must retain one original Q and its global certificates, establish the actual physical brane membership on the patch, and use the same original moving planes and weight in the completed operator construction. No weighted-translation isometry, frame covariance, recovery selection or sliced inverse follows from this source alone.

## Exact dependency checks

| Reference | Logical repository path | SHA256 |
| --- | --- | --- |
| `b30d10143d66139d37ee53b07e0e9b0f11ef7eb5` | `JainFirst/Unconditional/ContinuationPreglueResidual/AmbientOrdinaryGrowingOverlap.lean` | `6cef30a2245eb6ef7075e51f5015156406fade969f8efd3cfe1140c963a3458e` |
| `b30d10143d66139d37ee53b07e0e9b0f11ef7eb5` | `JainFirst/Unconditional/ContinuationPreglueResidual/AmbientOrdinaryGrowingBoundary.lean` | `081bb88157243ff3b0a5282e908c199ac20a36daaee5a0ac83f40c279d1d109c` |
| `823065e09d10b0251c770b0f399ce9424fd15f50` | `JainFirst/Unconditional/ContinuationBreakingPreglue/Main.lean` | `a46506114bff6039acdacbc66171f666ef42318f1476d8f2ff4fd77467a327a2` |

The exact cutoff source used for the support comparison is the earlier reviewed `b80a6578a4986a109c76c0869688c60faa1c0a99` owner, SHA256 `4055ba21906d211a76436ddf7995ace957fb74a784f4972c0d08a4f90cf7e83c`.

I found no concrete mathematical or inspected-API blocker. No Lean execution, cache mutation, active ordinary/geometry source change, contribution-manifest change or workflow activation was performed. The larger continuation breaking/sliced-inverse action remains Open.
