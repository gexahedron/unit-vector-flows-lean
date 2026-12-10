# Independent review of the first ordinary-splice compiler repair

**Result: PASS for the exact proof/API repair scope. No successful compiler repair, fresh replay or audit acceptance is claimed.**

## Original executable diagnostic

I independently read the original incremental log from [run 48572501734, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48572501734), with orchestration `c8345c29fd2c645f6da051644608a6ab0a8ee8c0` and immutable proof source `8d7032bccce47558ddc5b85416777ad322d7ed07`. The log is 13,226 bytes, SHA256 `f3334c20988038414f94d4a142514d6723ec53854c744b1ce26cd1d5f05197f0`. Its original summary is 4,002 bytes, SHA256 `4b77428c89537a5d5c851987e6622d6327ea10f832748204477eee0548f6b580`: failed, exit 1, 611.14533162117 seconds.

The actual log reports a derivative-composition normalization error and two addition-side errors in RegionalFiberDifferenceFirstJet; one addition-side error and the deprecated ContinuousLinearMap.sub_apply warning in SpatialCoefficientFirstJetFiberBound. Incremental failure prevented the fresh/audit gate. The two downstream SpliceCoefficients sites below were not reached and are identified separately as a direct static consequence of the same addition API.

## Exact repaired files

| Logical repository path | Original SHA256 at 8d | Reviewed repair SHA256 |
| --- | --- | --- |
| `JainFirst/Analysis/RegionalFiberDifferenceFirstJet.lean` | `83c17191c83c122bf580e91b3134fa3438f8e374a3072560dadffa101de899e8` | `d88e91b404ed82958e8c72fd915095d4afc4273cff6d5661ff37fbfad89aca49` |
| `JainFirst/Analysis/SpatialCoefficientFirstJetFiberBound.lean` | `aaceb3daaedf44703d70550ca3ff87ca3daae3f37654eb7ab21c277cf5ea2340` | `1e0751ea78578ab1c8b206486b8a015432f3769fc0051fba6d7256151edf79bf` |
| `JainFirst/Pairwise/NativeContinuationPreglueOrdinarySpliceCoefficients.lean` | `2195bca7882684a7b1fcce226c8b5ccf3b1484400085ebc3e4208364020b4952` | `668372fadb10f7ecd166868dd0e88eff79c709dd5e10200f2f19d4fcc0ccf60f` |

The repaired Git blobs are respectively `ca061dc9e47be21f1dca9d119b0ced23006f1be6`, `ce30887e7a4066fe18b84e8bf4a9fb5493398ccc`, and `bf72eb48433d1b8ce80914ccdf0351b75274b59f`. Their sizes are 4,244, 6,159 and 14,325 bytes.

I read every old/new diff and independently reversed all eight specified replacement occurrences. Each reversal reproduced every byte of its immutable 8d source. All six public theorem headers in the three affected owners are textually unchanged, as are all imports, options, explicit premises and existing definition bodies. No root, audit, contribution manifest or controller is modified by these proof changes.

## Mathematical and API checks

RegionalFiberDifferenceFirstJet now gives hPd the explicit type `DifferentiableAt ℝ P (a z, e z)`. This is the same fact derived from the original smoothness and point membership. The chain-rule proof then uses `simpa only [H, P, Function.comp_def]` to identify the actual local H with the composition of that same P and the pair of original fields. No differentiability or bound is added as an input, and the derivative target remains unchanged.

Its two order steps use `add_le_add (le_refl _) h`, preserving the left norm summand and applying the established inequality to the right summand. SpatialCoefficientFirstJetFiberBound uses the opposite explicit placement, `add_le_add (norm_add_le _ _) (le_refl _)`, to expand the first norm in a sum while retaining the final summand. These applications match the actual displayed inequalities without relying on the pinned API's counterintuitive left/right shorthand names.

The deprecated `ContinuousLinearMap.sub_apply` is replaced by the diagnostic's stated `sub_apply`. The full four-term spatial coefficient symbol and its derived three-term difference remain unchanged.

The negative and positive SpliceCoefficients bounds contain two occurrences of the same addition-side pattern around hTransverse. Their repair uses `add_le_add (le_refl _) hTransverse`, retaining the value norm while bounding only the transverse derivative by the full derivative. These are proof-local static repairs supported by the observed API mismatch; this review does not present them as newly reproduced compiler failures.

The original compact constants, quantifier order, actual recovery Q, source shifts, physical readback, original tube radius and original weight are preserved. I found no concrete mathematical defect in this delta. Subsequent successful elaboration, all seven fresh roots and the actual audit remain required; none is inferred from this source review.
