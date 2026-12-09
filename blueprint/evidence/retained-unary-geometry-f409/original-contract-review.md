# Independent original-contract review: retained unary geometry

## Decision and version scope

Independent source review finds the final implementation fits the unchanged original action `ordinary-low-dimensional-compactification--native-geometry`. No additional target premise, selected-datum replacement, index calibration, or manuscript correction is needed for this action. Root records mathematical acceptance separately; this note reviews the source-to-action fit and does not substitute for compiler evidence or close other compactification actions.

Reviewed proof: [`f1fcd301b87de447b7443ea20cfeda11ec55df67`](https://github.com/gexahedron/unit-vector-flows-lean/commit/f1fcd301b87de447b7443ea20cfeda11ec55df67), tree `61444e476c820bb682c71e09c4152a4b956a3ee4`. Original action was read at main `92b972e92636a41ea33a76d320bec256e4288ce2`; its complete JSON record has SHA256 `9ecd03c422d3c912dbe48d61a16ed0b396eaa86a7df0b52cc59f9774ea1f34c6` under Python `json.dumps(record, sort_keys=True)` encoding. It is still Open in that pre-integration snapshot.

Reviewer `/root/frontier` independently reviewed Core, Stage and Trine, authored by `/root/paper_audit`. The reviewer independently authored Consumer as an application of those producer APIs; this is disclosed rather than presented as an independent review of the reviewer's own consumer. The final producer and Consumer signatures were cross-reviewed by their respective other author. All five local source byte strings were checked against the final frozen public-source snapshots in `geometry-inline-47956577981-expectations.json` before this note was written.

## Contract findings

- **Exact retained data.** Core's four-field geometry assigns every auxiliary pair the supplied Q and proves its designated pair equality by `rfl`. Stage specializes it to the arbitrary original `P.data s`; neither s nor the original ordered Hamiltonian chords is replaced. The same theorem includes s = ∅, exercised explicitly by `Consumer.base_original_readback`. Trine specializes the same construction to the supplied `F.data aL`; no local packet, weight or regular member is reselected.
- **Actual marked data and quotient.** `markedStripData` is proved from the published explicit unary strip expansion. `realization` discharges the published `UnaryStripRealization` contract. The named quotient homeomorphism has the original `StripModuli input output` as codomain; its apply theorem sends the original configuration point to exactly the named readback strip's translation class. This establishes the common explicit geometry and extraction-stability input for later consumers; it does not assert their separate compactification theorems.
- **Physical map, energy and complete class.** Stage and Trine readback simultaneously identify the compactified map, its finite-strip physical map on `Floer.closedStrip`, energy and the full signed integral class. Stage uses exactly the original `mixedStagePairClassMap G s` boundary-label inclusion. Trine keeps the original polygon class itself. These are equalities of integral classes, not merely area, Maslov or mod-two equalities.
- **Actual boundary structures and Maslov functions.** Stage's boundary structures agree with the original datum at t = 0 and t = 1 by `roundBoundaryData`; its Maslov functions are the literal `mixedStageDiscMaslov`, with the published native selected-stage functions identified directly. Trine uses `F.roundBoundary` and the original `trineNativeBoundaryMaslov`, retaining its lower-side `trineRelativeMaslov` restriction.
- **Same-B Bool transport.** Final Trine and the independently authored Consumer explicitly transport the very same B along `stripLabels globalTrine globalEquators side = (if side then globalEquators else globalTrine)`, proved by cases on side. `congrArg DiscClass` and `Eq.mp` reconcile the two presentations of one physical boundary support. No new disc class or homomorphism is chosen. The inline proof in the exported declarations also avoids the previously diagnosed inaccessible-private-helper issue.
- **Closedness retains the graph witness.** `Stage.label_closed` explicitly includes φ and obtains closedness from the actual valid compact brane; its quotient and realization use that very proof for both designated labels. Trine uses the original compact trine/equator embeddings. Neither caller supplies a target closedness hypothesis.
- **Auxiliary completion is within the original action.** The action expressly leaves auxiliary labels, unused ordered pairs, higher arities and parity unspecified. Core's block polygon completion and auxiliary degree zero therefore meet this action's stated scope. No parity/index theorem is claimed for that degree, and actual native boundary Maslov functions are supplied separately as required.
- **Consumer premise review.** The three consumer heads take only the original stage/local data, full ordered chords and the configuration to be read back. Realization, marked-data equality, boundary-structure equality, Maslov compatibility, quotient readback and class identification all occur in their conclusions and are discharged by the producer APIs. All three standard-three axiom guards remain present.

## Frozen source identities

| Source | Git blob | SHA256 |
|---|---|---|
| Core.lean | `c42c00c3921936235bcbf170c36b458ddf95bff0` | `7ea4e18b186a69ab84e44fdd176af2e9b7a70ca7fa71ef635cd969d4cb7c0008` |
| Stage.lean | `21dec4eff1635fc02f7282cccc95633d26d64e0f` | `d8967df0282d70efc3b7d8079c5f103d7cb57fac3bdbf3084addf8bc161910c6` |
| Trine.lean | `cb375559c16de3bb09e571e73421373879a5c512` | `eef3a815a9cea90a9da60b324877258c76f54139c9d2694c8e494a7c6317ebe5` |
| Consumer.lean | `124330be98bd3962a17d9ad5e2783bbe8d08bd82` | `e1d74eb976ef05b5f7795db575c275fa38f92f9095667736ae5f6c29c2e6e415` |
| Audit.lean | `e71dd68f1497c0c3b86b27e30868b505f861b9dd` | `776e2c519ba2e243df75a4eb236374a52dc34674b8502b1479ee77c0be4ec7b2` |

## Evidence boundary

The separate successful hosted run is `47956577981`, artifact `16121382247`. Its independently checked compiler/audit report is `geometry-47956577981-independent-review.json`, SHA256 `946a2b5883c6dbc8df0fd8c11b3f9368117d444c1bb45115c0c36b9ec8c44eed`. Build_setup reports five fresh roots, thirty output parts, fifty-seven origin-owned declarations, four private declarations, forty-three required public heads, three implementation origins, and only the standard three axioms. This note relies on that separately authenticated report for compilation; no compiler, CI polling or raw-artifact revalidation was performed for this source review.
