# Local selected-section contract review

Status: **static original-contract review; no compiler or blueprint acceptance**.

## Sources

This review uses the active catalogue at [d053b6bc](https://github.com/gexahedron/unit-vector-flows-lean/blob/d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231/blueprint/atomic/catalogue.json), after PR173 was merged:

- [parameter-data record](https://github.com/gexahedron/unit-vector-flows-lean/blob/d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231/blueprint/atomic/catalogue.json#L26931)
- [parameter-sections record](https://github.com/gexahedron/unit-vector-flows-lean/blob/d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231/blueprint/atomic/catalogue.json#L26959)
- [identity-face record](https://github.com/gexahedron/unit-vector-flows-lean/blob/d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231/blueprint/atomic/catalogue.json#L27051)

The unchanged paper is `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, SHA256 `f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e` at the same pin.

## What the original statements require

The identity-face statement quantifies over every ordered pair of complete chords and every native solution of the literal identity datum `H_0 = ofStripData A`, on the stationary starting track. It asks that the state derivative of the parameter-sections joint section at that solution and at the retained weight be surjective. Its assumptions require the same selected member, complete chords and positive weight at every proper cylindrical stage, including the empty stage. Its missing comparison is the actual continuation state operator versus the original certified cylindrical operator.

The parameter-sections statement asks for joint smoothness of the full native residual in the original state, geometric parameter and permitted relative perturbation. Its assumptions require the identical homotopy family and moving tracks, the parameter tangent in the same frame/completion, and local native zero correspondence including relative boundary charts. The metadata key `witnesses.homotopySection` identifies this action as a retained witness source. It does not state that every local chart is represented by one function with a common state-space domain, or require a separately assembled global atlas before the identity derivative can be compared.

The parameter-data statement does require one retained homotopy family `H_{tau,c}`. That is the geometric equation and boundary-track family; it is not a demand to identify all local Banach chart domains.

## Consequence for the concrete adoption

A local packet chosen once for each native centre is sufficient for this identity comparison, provided the identity theorem is about that packet's actual joint section. Merely constructing another compatible packet alongside an independently selected section remains insufficient.

The prepared active export `retainedMovingSection_at_regularMember` names the actual selected packet. Its `_native` theorem uses that packet's reference, section and native properties. Its `_identity_regular` theorem states surjectivity of the Fréchet derivative of that same `sectionMap`. The zero-neck branch supplies the original certified `C` and canonical `Q.restrictedTube` to the native producer; it does not compare with an independent reference choice. The generic nonzero branch retains the previous producer.

After this active local selection is compiled and adopted for the parameter-sections witness, no separate global-atlas compatibility premise is needed for identity-face regularity. The native zero correspondence and relative boundary chart obligations remain in the original parameter-sections predecessor. They must be established for the selected local sections, as that predecessor already requires. This is not a new sixth hypothesis, and it is not a reason to demand unrelated closed-range or finite-kernel data in the identity proof.

The old generic existential wrapper can remain available. Its existence does not dictate an independently chosen section as the action's unique witness. The original witness bookkeeping must identify the new explicit retained packet as the local section used in the continuation homotopy proof.

## Quantifier and witness map

| Original requirement | Prepared construction |
|---|---|
| The retained cylindrical member `A` | The existing `retainedData hQ W p s b`, with `S` and `hStage` from the original selection |
| Full ordered chords | `input.val` and `output.val` are retained; `zeroNeckChord` transports only equal boundary carriers |
| Every native identity solution | `zeroNeckOrdinaryStrip` accepts an arbitrary native `u₀`, preserving its map, endpoint paths, equation and energy |
| Literal identity datum and track | `translatedData_zero`, `lowerTrack_zero` and the starting-profile equality |
| Both starting profiles | `exists_startingProfileRegular` retains exactly `S.outSelect` or `S.inSelect`; the incoming case uses the original `edge ∉ s` requirement |
| Empty proper cylindrical stage | The proper-stage criterion is `edge ∉ s`; no `s ≠ ∅` restriction is introduced |
| One original weight | Every state space and operator uses the supplied `δ`; the chart radius is restricted, not the weight or completion |
| Actual state operator | `zeroChosen` proves the produced operator equals `C.linearization`; `selectedSection_identity_stateDerivative` and the active export identify the actual selected Fréchet derivative |
| Full local joint section | `NativeSectionChosen.properties` retains all nine native blocks, including parameter derivative, smooth-core zeros and completed weak equation |
| No target-Fredholm premise | No closed-range, finite-kernel or target-surjectivity assumption is added; onto-ness comes from the original retained cylindrical regularity |

## Original dependency boundary

The five predecessor links stay exactly:

1. `cylindrical-test-curves--all-strip-regularity`
2. `continuation-analysis--parameter-data`
3. `continuation-analysis--parameter-sections`
4. `continuation-analysis--common-weight`
5. `cylindrical-test-curves--selected-comparison-endpoints`

At the reviewed main pin the first, fourth and fifth are Proved; the two parameter actions are Open. The candidate is attached to their literal published round-trip family `translatedData` and its original selected comparison families. An eventual different family or section choice would have to preserve the same original witness contract; one cannot infer regularity for an unrelated chosen chart from this construction.

Once compiled, actually adopted, and independently accepted, the operator-identification part of identity-face has no additional unproved global-assembly obligation. A dependency-aware status may still disclose the two original open parameter prerequisites. Before those gates, the action remains Open. This review does not perform a status transition.

## Paper correspondence

The step occurs in the proof of [Proposition `prop:cone`](https://github.com/gexahedron/unit-vector-flows-lean/blob/d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1155), rather than a separately labelled identity-face lemma.

- [The round trip at zero neck](https://github.com/gexahedron/unit-vector-flows-lean/blob/d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1306) has stationary boundary at `T = 0`. This does not restrict the quantified solutions to constant strips.
- [The relative homotopy formula](https://github.com/gexahedron/unit-vector-flows-lean/blob/d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1360) fixes the selected comparison parameters and sets both relative multipliers to zero at zero neck. The Hamiltonian then vanishes while the selected complex structure is retained.
- [The chain-homotopy argument](https://github.com/gexahedron/unit-vector-flows-lean/blob/d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1422) uses a one-parameter regular moduli problem. It does not prescribe one global coordinate chart for all strips.

The compatible local choice formalizes the identity-face regularity needed here. No paper amendment is indicated by the reviewed contract.
