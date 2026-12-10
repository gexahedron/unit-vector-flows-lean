# Whole-strip continuation preglue closeness

The original action `continuation-maps--breaking-preglue-closeness` now has a checked implication for the same retained breaking pair, original strip sequence and phase-normalized necks. Its application remains **Conditional** on the original index-one broken-convergence and phase-normalization producers. The original statement, assumptions and all four prerequisite arrows are preserved.

## Mathematical result

For each original paper continuation problem, let the supplied strips have smooth compact convergence to the retained central component and, at the original escaping centres, to the retained autonomous component. Assume the original total energies converge to the sum of those two component energies. For the same supplied neck lengths tending to infinity with `R - |a|` tending to zero, and the same retained chord-flow coordinates and actual preglue certificates, the continuous-map distance to that literal preglue tends to zero on the **entire compactified square**.

The theorem covers both breaking signs and all nine original `PaperContinuation` constructors, including every ordinary stage and both selected-moving directions. It retains the original data and moving lower boundary track.

The principal declarations are `NativeBreakingPreglueCloseness` in [NativeProperty.lean](../../../JainFirst/Unconditional/ContinuationPreglueCloseness/NativeProperty.lean) and `paperBreakingPreglueCloseness` in [Paper.lean](../../../JainFirst/Unconditional/ContinuationPreglueCloseness/Paper.lean), in namespace `JainFirst.Unconditional.ContinuationPreglueCloseness`.

## Why compact convergence suffices here

Local component convergence by itself does not control a long joining neck. The proof uses the original total-energy limit to supply the missing estimate.

1. Two component energy readings and the total-energy limit imply that every fixed window escaping both original centres has energy tending to zero. This is derived using disjoint windows and exhaustion.
2. Existing endpoint compactness and finite full-chord sets turn those small-energy windows into control near full chords.
3. Chord separation and connectedness identify the correct chord throughout the joining neck and both outer tails.
4. The small difference between the original centres and the supplied normalized necks transfers the required continuous readings without replacing either component.
5. The literal preglue's exterior formulas, flowed splice and unchanged end faces give the full-square distance estimate.

The compact and selected-moving family producers discharge the intermediate confinement assumptions. No extra confinement or residual-energy premise remains at the paper endpoint.

## Remaining original inputs

- `continuation-maps--index-one-broken-convergence` must produce the original smooth readings and total-energy convergence to the same retained central/end components.
- `continuation-maps--breaking-phase-normalization` must produce the same retained neck lengths with the original phase condition and `R - |a|` tending to zero.

The actual preglue construction and continuation end jets remain the other two original inputs. No new blueprint action is introduced.

The convenience `negativeConverges_preglue_closeness` and `positiveConverges_preglue_closeness` adapters expose the existing existential representative and centres once, then quantify over coordinates and necks for those witnesses. Quotient equality is not used to replace the representative while retaining its centres. The universal fixed-pair theorem is the action's primary basis.

## Verification and independent acceptance

The exact contribution manifest lists 16 implementation roots and one exhaustive Audit root. [Run 48515247291, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48515247291) succeeded at actual compiled push source `b10eb80dce8dbda315c1ee2ddd474a6db25a0314`; its Lean source bytes equal implementation source `9f6a9fbbf2a37484e4e6b55f24ac43366acc616f`.

All 17 roots have fresh passing strict receipts with stable inputs and 102 owned output facets. The Audit enumerates every declaration from the 16 actual implementation origins: 221 declarations, including 144 private and 77 exported declarations. It requires 42 named public heads and prints eight complete contract bodies. The only recursive axioms are `propext`, `Classical.choice` and `Quot.sound`; there are no unsafe, partial or additional-axiom declarations.

The first external checker rejected its incomplete exported-declaration inventory. That failed report and old checker remain preserved. A separately reviewed correction requires the exact 35 additional auxiliary-export rows, with no name-pattern exemption. The corrected checker passed on the unchanged original evidence. Author-separated reviewers independently accepted both the original mathematical contract and the evidence.

The [complete bounded packet and review history](https://github.com/gexahedron/unit-vector-flows-lean/tree/383c7239f0f92691fd54060833d867434c3da059/docs/validation/continuation-preglue-closeness-69a1/accepted-evidence) are durably committed. The packet includes all original owned outputs and receipts; borrowed dependency binaries remain in the authenticated original checkpoint and retain their explicitly recorded verification limits. No full dependency rebuild is claimed.

The machine-readable [acceptance](../../../blueprint/evidence/continuation-preglue-closeness-69a1/acceptance.json) and [independent mathematical review](../../../blueprint/evidence/continuation-preglue-closeness-69a1/independent-review-paper_review.json) record exact source, run, artifact and checker identities.

## Integration accounting

At integration base `188fe6093c418124f56034e20da6e59f71b024e6`, this action alone changes Open to Conditional: 733 actions and 1875 arrows remain, with 612 Formalized, 109 Open and 12 Conditional. The total Open plus Conditional remains 121. All fifteen actions retired by PR #263 remain absent, all 242 supporting additions from PR #201 are preserved, and the compact-path endpoint-arc action accepted in PR #264 retains its Formalized status. PR #205's identity-face regularity remains Conditional with all five original needs. Its sixteen changed Lean modules lie outside this proof's complete accepted 3358-module source and compiler namespace, so the original checked source remains applicable. The nineteen generic compact-escape documentation changes at `13c29c8c9b0a1e640124e35d07032774952cd8a3`, the accepted compact-escape and energy-convergence contributions, all other action records, the current frozen geometry and the manuscript are preserved. No manuscript correction was required for this result.
