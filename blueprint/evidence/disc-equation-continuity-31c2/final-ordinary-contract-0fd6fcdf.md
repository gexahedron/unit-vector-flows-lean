# Final independent ordinary and joint-contract review at source 0fd6fcdf

## Scope and exact source

This is the final source-contract binding by the trine proof author, independently reviewing the ordinary implementation and the root-authored joint contract. It supplements the detailed `review-ordinary-contract.md` preserved in the exact proof commit. I authored the three Trine modules; this report does not represent an independent correctness review of those proofs. Their independent review and exhaustive compiled-origin audit are separate records.

The reviewed mathematical source is `0fd6fcdf8cf404ab1b45fd589e537448ea84df43`. The completed fresh run is `48199369452`, with tested integration `8120a2aab65eb74d79555573b972817d1ce5447e` over actual base `91b15b1071cda809af2291ec25274899fa6ec472`. I read the exported source bytes and checked them byte-for-byte against the source commit's Git blobs. The three ordinary files retain the exact hashes covered by my prior published `2817737b` review; Main and the shared interfaces have the hashes below.

| Reviewed source or interface | SHA-256 |
| --- | --- |
| `JainFirst/Unconditional/DiscEquationContinuity/Main.lean` | `fd614567fa81117221a5c4a4c1ac06a6cb852e0ddd9e390893edcb3bbf857702` |
| `JainFirst/Unconditional/DiscEquationContinuity/Readers.lean` | `b1cced06d66b12c4abd869e1418fc009bc34c346b6105e0f7c449d1dae29b452` |
| `JainFirst/Unconditional/DiscEquationContinuity/Generic.lean` | `b5f25e8959089e9d51d739cdf4a45c5d265775c51d6aa8351017b6b992f4bc6a` |
| `JainFirst/Unconditional/DiscEquationContinuity/Ordinary.lean` | `51a304b580f1084c83e2ff281c30ca2734feb7a17db92f113ae4fc1cdc10751f` |
| `JainFirst/Unconditional/DiscEquationContinuity/OrdinaryBackground.lean` | `6a8d7f1ed13f5b97a7f27916f541f2115b321def0a369e7753afdeff6186802d` |
| `JainFirst/Unconditional/DiscEquationContinuity/OrdinaryModel.lean` | `bcbeb06df5de2f9a1bd46c978863f40cc910b8fb42b2a6218bfacd5b144870bb` |

The preceding detailed independent review has SHA-256 `0e2abd7ce7fada01620ae4e7d91178616126d5143b771b122f38b27a1231e3bd` at this source. Its original-contract assessment remains applicable to the exact ordinary and Main bytes above.

## Original action is preserved

The action is `face-pregluing--disc-equation-continuity`, titled “Prove scale continuity of the disc face equation”. Its original statement is:

> For each face, fixed node and positive base scale, the equations h_{epsilon1,epsilon}^{-1} composed with F_epsilon composed with g_{epsilon1,epsilon} of the retained W vary continuously in the C1 topology on one sufficiently small fixed source ball throughout a neighbourhood of that base scale.

Its original assumptions require exactly W and the local identifications of `face-pregluing--disc-scale-continuous-frames`, the entire original residual including its nonzero centre, and local continuity at positive scales without claiming convergence in a fixed Banach space at scale zero. Its two prerequisites remain the retained scale frames and the physical coefficient identification. No statement, assumption or dependency has been changed. The complete current Open node retains canonical digest `9ee1187d14d0fd692179bcf287f9771870a8a5ae21726f1d791b37bec8f87491`.

## The literal equation and original carriers

`pulledEquation` in `Readers.lean` at line 90 is exactly `(D.target a).symm ((Q a.val).equation (D.source a v))`. The codomain is the original L4 space for the conformal measure at the fixed positive reference scale. The source is the original completed conformal W1p space at that same reference scale. Main specializes D to the already named `ordinaryFrames` and `trineFrames` of the same W. No gauge, section, weight, physical value realization, coefficient or boundary trace is reselected.

Main's `pulledEquation_zero` at line 50 explicitly identifies the zero-state value with the transported original residual. It does not set that residual to zero. The ordinary parameter model retains the actual centre as its additive offset and uses the exact completed-source derivative and physical value readers.

`original_disc_equation_continuity` at line 87 quantifies over every `stage : Finset E`, every full retained ordinary carrier, every real attaching node and every positive reference scale. No nonempty-stage restriction is introduced. Its second branch quantifies over the complete original local-S carrier, again at every node and positive reference scale. The joint assembly therefore retains the full carriers required by the action.

## Meaning of C1 continuity

`LocalC1Equation` at Main line 38 first chooses one positive radius and one open parameter window containing the reference scale. Every state in that same closed ball lies in the original region for every parameter in the window, and the actual transported equation is smooth in the state there. For every parameter in the window and every positive tolerance, one parameter neighbourhood controls both all equation values and all actual state Frechet derivatives on the whole closed ball. The derivative distance is the operator norm distance for the original fixed source and target.

This is uniform C1 parameter continuity, with the required quantifier order; it is stronger than pointwise continuity or continuity of a derivative only at the centre. The smooth state assertion also prevents the totalized `fderiv` definition outside differentiability from making the derivative condition vacuous. The open retained gauge neighbourhood is itself open in positive scale, as provided by the accepted frame interface. Main shrinks the open-ball trine result to a closed ball of half the radius, preserving the same maps and parameter window.

`UniformStateC1On` at Generic line 26 records the same value/derivative uniformity on an open ball. `exists_uniformC1_of_restoredModel` at line 82 obtains it from the continuous parameter of actual readers, physical background and offset, together with a literal local identity to the known smooth Banach model. `UniformStateC1On.postcomp_isometry` at line 46 transfers the derivative bound through the fixed canonical target density isometry. Thus the final result is measured in the original target norm.

## Premises, manuscript and conclusion

The explicit hypotheses remain `StageWeight G φ P δ`, `W.PhysicalDomains`, and the original local-S range `0 < epsilonL < pi`. These are the original selected weight and physical-domain conditions used by the accepted frame/coefficient constructions. The existing selected-W producers retain one W together with its physical-domain property; the theorem does not assume a new continuity estimate, uniform inverse, correction, compactness or differentiability in scale. The detailed prior review records those producer interfaces and their same-witness use.

The manuscript source `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` retains SHA-256 `f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e`; the `eq:pair-square` label is at line 787. I found no mismatch requiring a manuscript amendment for this local positive-scale action. The review does not infer a zero-scale Banach limit or completion of the whole Jain proof.

**Independent source-contract conclusion:** the exact ordinary implementation and joint statement fulfill the original local equation-continuity obligation, using the same retained objects and all required carriers. No weakening or additional unproved geometric premise was found in this scope.

## Executable evidence boundary and current integration preflight

I inspected the actual fresh results packet: all ten records report passed, exit code 0 and stable inputs. The strict-results file has SHA-256 `1b14609024b522cd14e907724928bee75f81a256c9f131bab10344be2d33ad0a`. The inherited map has 32,851 entries, records stable inputs, and has SHA-256 `ec27b997ca1c2a54fc69f7662787e8dd65c7d3ddde87945eb7d5943610dadd00`. These observations bind this review to the successful packet; complete independent transport, actual-origin audit and artifact acceptance remain the evidence reviewer's separate responsibility. This report alone does not promote blueprint status.

At the latest completed Git fetch used for this preflight, current main was exactly the tested base `91b15b1071cda809af2291ec25274899fa6ec472`, tree `65cc9465f1aba236d2d8e82ca6cf1a71f5679ca6`. Consequently the full Lean/configuration/paper/metadata delta from the tested base is empty, including every imported dependency. The isolated metadata checkout is clean, all 4,919 prepared files match actual Git blobs, and the existing read-only builder validation passes. The action remains Open. This is a comparison at that immutable observed main commit, not a claim about later updates or a later merge.
