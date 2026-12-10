# Original relative Fredholm case map — session 23c584

## Source scope

This review maps the nine original `PaperContinuation` constructors in
`JainFirst/Pairwise/NativeSelectedContinuationRegularityPaper.lean`
at main `d1cf2d300aa274b477404feb7015d54a418ae919` to the relative
Fredholm producers. The explicit physical, literal-final and incoming
presentation adapters are saved at source checkpoint
`835d0baa06e78d5b7ab34ad6bfd55795d79cb812`.

These are source-level correspondences. Kernel acceptance requires the
complete explicit contribution manifest and its fresh actual-origin audits;
neither a generic PR status nor this review substitutes for that evidence.

## Both original round-trip orientations

Each compact theorem quantifies over an arbitrary original middle datum
`B`, original forward family `Qf : CompactContinuationFamily A B`,
original reverse family `Qr : CompactContinuationFamily B A`, both retained
members `bf,br`, and the actual relative parameter `p₀`. Thus the outer
endpoint of each orientation is instantiated separately. No ordinary
one-way datum is substituted for `selectedCompactRelativeData`.

| Original constructor | Original outer endpoint(s) | Explicit relative producer |
| --- | --- | --- |
| `ordinary` | `Pminus.data s` or `Pplus.data s` | `exists_ordinaryRelative_geometricFredholm`, at that same outer ordinary family and stage |
| `compactPhysical` | The original physical seed `originalHeightData ... i` | `exists_cylindricalPhysicalRelative_geometricFredholm` |
| `compactFinal` | The literal original final datum `originalFinalData ... i` | `exists_cylindricalFinalRelative_geometricFredholm`, on its own `chordFinalLowerBrane` |
| `ordinaryToIncoming` | Ordinary member or physical seed at `(s,false)` | `exists_ordinaryIncomingRelative_geometricFredholm` or `exists_cylindricalPhysicalRelative_geometricFredholm` |
| `incomingToOrdinary` | Physical seed at `(s,false)` or ordinary member | The same two preceding producers, at the actual outer endpoint |
| `selectedCompact` | The unchanged `Q.data pminus i` or `Q.data pplus i` | `exists_selectedCompactRelative_geometricFredholm`, at that exact selected parameter |
| `ordinaryToSelectedIncoming` | Ordinary member or unchanged `Q.data p (s,false)` | `exists_ordinaryIncomingRelative_geometricFredholm` or `exists_selectedCompactRelative_geometricFredholm` |
| `selectedIncomingToOrdinary` | Unchanged `Q.data p (s,false)` or ordinary member | The same two preceding producers, at the actual outer endpoint |
| `selectedMoving` | The same retained moving member, either Boolean direction | `exists_retainedMovingNativeSection_fredholm`, retaining both original families, both selected members and both relative Hilbert coordinates |

The formal incoming adapter uses
`nativeTraceEndStageBrane_false_eq_nativeStageBrane`. It changes only
membership proofs when it presents the original ordinary chord and solution
on the incoming trace brane. The two complete chord maps and `u.map` are
literal fields of the transported records. It does not identify distinct
moved lower branes.

## Original certificate suppliers

The ordinary producer uses `OrdinaryStageAllStagesAdmissible`, including
the empty stage; the original chord-carrier theorem handles a chordless
full-stage branch. The selected compact producer uses the existing
`CompactMemberSpectralWeight` and `CompactMemberRateWeight` at the
unchanged selected member.

The physical seed producer extracts both spectra from
`(hCyl.2 i).2.2.1` and supplies
`cylindricalPhysicalEndpointEndJets ... hCyl`.
The literal-final producer calls
`retainedCompactCylindricalFinalSpectra` for each actual final chord and
supplies `cylindricalFinalEndpointEndJets ... hCyl`. The latter spectra
retain the original final chord through the proved full-chord equivalence;
the final lower is `chordFinalLowerBrane A Vertex`, with its existing
Hamiltonian-flow Lagrangian proof.

Here `hCyl : CylindricalCompactEndsAdmissible ... δ` is the established
original endpoint packet field: after the original regularity source
extracts `hEndpoints`, it sets `hCyl := hEndpoints.1.2.2.2.1`.
No spectrum, end-rate, end jet, boundary geometry or Fredholm assumption
has been newly introduced for the seed/final wrappers.

## Same native section and completion

Every compact result returns one `RetainedCompactSectionConstruction P`
inside `OriginalCompactRelativeFredholmAt`, preserving the original native
solution map, endpoint maps and weight. That same `P` exposes its
`nativeSection` contract and owns the state and state-plus-neck derivatives.

The moving result retains one `C/G/F` tuple and its literal
`spatialRelativeSection`; the compiled adapter target is the merged
`RetainedMovingNativeSectionAt` API. Its forgetful theorem returns the same
reference, section, state derivative and parameter column. A separately
chosen earlier existential reference is not asserted equal to this one.

The geometric derivative varies the state and original real neck while
fixing the original relative Hilbert coordinates. All of those Hilbert
coordinates remain in the full parameter column. These conclusions do not
supply numerical Maslov-index attachment, universal onto, zero recovery or
atlas coverage, which remain separate actions.
