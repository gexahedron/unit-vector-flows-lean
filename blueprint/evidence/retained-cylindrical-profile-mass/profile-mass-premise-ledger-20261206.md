# Premise ledger for the selected cross-block theorem

Source reviewed: commit `a36bf0d6cc5575891dbb517845ae62de3bb29502`. This is a source-scope ledger; final hosted acceptance was still running when it was prepared.

## Exact theorem and meaning of “unconditional”

The closing declaration is
`JainFirst.Pairwise.NativeCylindricalProfileMassSelected.select_originalPacket_regularCylindricalMembers_noConcentration`
in [NativeCylindricalProfileMassSelected.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Pairwise/NativeCylindricalProfileMassSelected.lean).

**It proves concentration exclusion for the original selected cylindrical members under the original selector’s geometric, family, and parameter hypotheses. No separately supplied `hEI`, `hMass`, or `hReg` premise is added.** “Unconditional” here means that those formerly separate analytical conclusions are discharged for the same original data and selected witnesses. The global Jain conclusion still has further obligations.

The section context and every explicit input are identical to
`JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity.select_originalPacket_and_regularCylindricalMembers`
in [NativeCylindricalSelectedAllStripRegularity.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Pairwise/NativeCylindricalSelectedAllStripRegularity.lean). A direct source comparison verifies this equality, preservation of its complete conclusion, and exactly one call to that original selector.

## Hypotheses that remain

| Input | Exact mathematical role |
|---|---|
| `V`, `E`, `G`, `φ`, `edge` | Finite vertex/edge types, decidable edge equality, a graph, a trivalent incidence labeling `φ : ∀ v, Fin 3 ≃ G.Incident v`, and a distinguished edge. |
| `R`, `hR`, `[Fact (R < 1 / 8)]`, `T` | A radius $0<R<1/8$ and a `NativeCylindricalTestWindow hR` for the literal completed trace. The lower structure and `manuscriptUpper hR edge` are the original prescribed structures. |
| `a`, `U`, `Q`, `hQ : EndMembers … Q` | The supplied end height, collar carrier, and native Hilbert/Cayley end family. `EndMembers` includes preservation of the Hamiltonian, endpoint structures and chord germs, finite nondegenerate end-chord carriers, and common lower final-frame data. |
| `hU : EndCollar … a U` | `U` is closed and every seed end-chord start, for every end index, lies in its interior. |
| `hEsc : CollarEscapes … a U` | Every end family over that collar, at every parameter/end index, has the escape and regular free-region visit properties for its nonstationary end strips. This substantive inherited condition remains explicit. |
| `axes`, `ha : GenericHeightAxes G φ axes` | The supplied ordinary-stage height axes have nondegenerate chord endpoints simultaneously at every stage. `axes` and the already supplied end height `a` are separate inputs. |
| `ε`, `hε`, `hπ` | $0<\varepsilon<\pi$. |
| `endAllowed`, `hEndOpen`, `hEndNe` | Any prescribed open nonempty set in which the selected end parameter must lie. |
| `allowed`, `hOpen`, `hNe` | For every finite stage `s`, a prescribed open nonempty set in which its selected member parameter must lie. |

The defining sources are `JainFirst/Unconditional/CylindricalEndData/Interfaces.lean` (`EndFamily`, `EndMembers`, `EndCollar`), `CylindricalEndData/Escape/Interfaces.lean` (`CollarEscapes`, `EndEscape`, `EndVisits`), `Unconditional/OrdinaryStage/Interfaces.lean` (`GenericHeightAxes`), and `JainFirst/Pairwise/NativeCylindricalTestConfiguration.lean` (`NativeCylindricalTestWindow`). The latter also provides `nativeCylindricalTestWindow` from the existing trace/radius hypotheses. Full pinned paths and source hashes are in the accompanying JSON ledger.

## The original witnesses are preserved

One original selector call returns the same:

- Positive cap `β`, positive rate, and weight $0<\delta<\beta$.
- Local family `F` and parameter `aL`, with the complete `OriginalLocalPacket` and `OriginalPacketCylindricalWeight` at that weight.
- Stationary regularity and the original `RetainedCrossRegularAt` family of conclusions.
- `pStar ∈ endAllowed`, with its end-tuple and diagonal regularity.
- `S : RetainedSelectionWindows hQ T pStar δ` and one `bStar s ∈ allowed s` for every stage, with `SelectedStageParameterRegular` on those same selections.

The new proof appends two predicates to this unchanged conclusion. It does not choose another packet, weight, end tuple, stage parameter, or section selection.

## Exact scope of the added conclusions

For every stage `s` with `edge ∉ s`, including the empty stage, fix the member
`retainedData hQ T pStar s (bStar s)` and full exterior chord paths over the two distinct incoming crossing points, in either order. Every sequence of strips for this same fixed datum and these same fixed chords, with selected full index two at each term, satisfies:

1. `SelectedStageCrossIncomingNoConcentration`: its original energy does not concentrate.
2. `SelectedStageProfileConcentrationEmpty`: every supplied actual full-ambient profile of that sequence has empty concentration set at its own longitudinal centres and any positive extraction cost.

These are conclusions for the selected parameters `bStar s`. The intermediate theorem `selectedStageCrossIncomingNoConcentration` takes a stage regularity certificate; the closing selector theorem obtains that certificate internally. The incoming conclusion is restricted by `edge ∉ s` and `CrossIncomingEnds`. The theorem does not quantify over sequences with changing members or changing exterior chords.

The contradiction retains one chain throughout. A concentration hypothesis supplies an actual retained profile chain `c` with

\[
E(c)+2\pi\le E(u_0).
\]

The proved identity for that member gives `chainIndex c ≤ 0`; regularity of the same selected member and its distinct exterior chords give `chainIndex c > 0`. The chain is constructed under the concentration hypothesis. No general chain decomposition of every sequence is asserted.

The unconditional mass/index declarations are `retainedData_{outgoing,incoming}_{retainedChain,profileBubbleMass,retainedChain_indexNonpos}` in `JainFirst/Pairwise/NativeCylindricalProfileMassUnconditional.lean`. They use `JainFirst.Unconditional.CrossBlock.RetainedMember.retainedData_{outgoing,incoming}_relativeChainEnergyIndex` from `JainFirst/Unconditional/CrossBlock/Energy/RetainedMemberEnergyIndex.lean`. The index comparisons are `chainIndex_nonpos_of_budget` and `chainIndex_pos` in `JainFirst/Unconditional/CrossBlock/TotalIndex.lean`.

## Separate obligations remain

The pinned blueprint still marks the following broader tasks Open; this contribution does not close them:

| Obligation | Representative exact action |
|---|---|
| Full Jain theorem | `target` |
| Complete cross-block index-two boundary classification and compactification | `cross-block-equation--index-two-boundary` |
| Actual broken-end weight multiplication and weighted off-diagonal identity | `cross-block-equation--broken-end-weights`, `cross-block-equation` |
| Coherent gluing families and subsequent required collars | `strip-gluing--trine-coherent-corrections`, `strip-gluing--stage-coherent-corrections`, `continuation-maps--boundary-gluing` |
| Continuation parameter compactification and bubble exclusion | `continuation-homotopies--parameter-compactification`, `continuation-homotopies--negative-bubble-remainder` |
| Identification with the actual comparison complexes | `cylindrical-comparison` |

The supporting exponent/weight corollaries in `NativeCylindricalProfileMassWeights.lean` remove their independent mass-budget premise. Their explicit energy–index and regularity arguments, actual profiles, ordering, and small-complementary-mass inputs remain as stated. They do not establish the entire broken-end weight action or weighted boundary identity.
