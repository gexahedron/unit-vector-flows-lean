# Initial readout retention for actual selected compact members

Status: **UNCOMPILED research proposal; independent review and compiler acceptance pending.**
Action: continuation-maps--breaking-sliced-inverse (#213). Author: witness_geometry.
This package is separate from the frozen four-owner compact directional bundle.

## Scope and result

One new owner covers the three existing selected-compact branches:
- SelectedCompactFamilyRegularWithReadout;
- OrdinaryToSelectedIncomingFamilyRegularWithReadout;
- SelectedIncomingToOrdinaryFamilyRegularWithReadout.

Each residual theorem starts from the same OriginalPacketCylindricalWeight, EndMembers certificate and supplied family. It keeps the literal selected endpoint data Q.data pminus i, Q.data pplus i or Q.data p (s,false), with their actual selected complex structures and original Hamiltonians. It retains readout geometry with the same final C/x regularity witness.

Source: JainFirst/Pairwise/NativeSelectedContinuationSelectedCompactReadoutSelection.lean,
20680 bytes / 368 LF lines, SHA256 5429ef6a1afea9bb1ce11d1c3e67a0d8387ec21f8296c4855805610fdc8ea034, Git blob 587597e7b77bdb45d0783a1bcdb0b6801f40874a.

## Reuse and bounded change

The source is adapted from the frozen f969 ReadoutCompactSelected owner (SHA5c121bbb). All nine public declarations, including all three complete predicate bodies and six complete public theorem proofs, remain unchanged.

The old historical ReadoutIncoming import is replaced by a public import and direct import-all of the frozen f0ca initial-selection owner. A single private helper invokes f0ca's existing generic named-brane chart factory and then the production property-preserving Sard theorem. Only the three private fixed-pair calls are redirected to this helper, with the same explicit original hR.

Reversing exactly the import replacement, module comment, added helper and three call-site replacements recovers every historical source byte. Separately, all three family definitions, three fixed-pair private proofs and three packet-level residual proofs erase to the current main production declarations after removing only the added geometry property and strong-name suffixes.

The f0ca factory is not copied. The private helper cross-owner call is exposed through direct import-all; this is an explicit pending elaboration check, not an assumed compiled API. Root's f0ca source review at0459debee3114d0ab9e98653908cb87735fe8c2f does not confer compiler acceptance on either owner.

## Why the geometry precedes Sard

The new selectedCompact_initialResidual helper uses the genuine graph vertex and trace-end branes and their actual Lagrangian embeddings. For every parameter c and actual continuation strip u, it calls ordinaryIncoming_initial_namedChart from f0ca. Despite that private helper's original name, its declaration is generic over the two named compact branes and endpoint data. Its result contains C, the equal centre parameter/map and Nonempty (ChartReadoutGeometry incl C).

That complete chart factory is the input to residual_nativeRegularAtWithChart_of_retainedCharts. Thus the geometry property belongs to C before the local Sard/countable-cover construction. The resulting arbitrary represented x carries the same C, its original state domain/core, represented map, zero, Fredholm derivative, original index equality and surjectivity.

No stronger property is inferred from a previously chosen weak NativeRegularAt witness. The final x is not asserted to be zero, nor is the final chart centre parameter identified with the current c.

## Original packet discharges all new helper inputs

For two selected compact endpoints, the original hSpec provides the literal physical EndSpectralRealization at pplus and pminus. The original hRate supplies the actual final-frame decay witness for each complete chord and sign. The production selectedCompact_endJetsAt theorem returns full physical end jets after its genuine final-frame transfer. This proposal does not substitute a zero-Hamiltonian model for Q.data p i.

For ordinary-to-selected-incoming, the positive end uses the same selected p, while the negative end uses the original ordinary P and hOrd. The reverse branch interchanges these roles exactly as in production. The complete incoming brane identity casts only the ordinary chord's boundary membership; its full path and actual potential remain unchanged.

The two endpoint jets give the existing global closed-strip jets. Finite endpoint carriers come from the same hQ and the existing ordinary chord finiteness theorem. All these proof terms are unchanged from the historical stronger adapter and exactly match the current weak production proofs after geometry erasure.

The proof-only hOrd/hSpec/hRate hypotheses remain explicitly included in the two local fixed-pair theorems. The public packet wrappers explicitly omit those auxiliary section hypotheses and rederive them from their declaration-local hWeight. There is no hidden assumed regularity, Fredholm-for-all-slopes, right inverse, smaller weight or second selected end member.

## Selection order and remaining work

The supplied pminus/pplus or p and family K are fixed first. The result is residual in the original continuation parameter c. No parameter-selection call appears here. An upstream INITIAL common intersection may use these residual conditions together with the other paper branches and then choose one c. Forgetful projections supply the original weak family regularity at that identical c and with each identical C/x witness.

The current main PaperFamilyRegular is still weak. Neither this source nor f0ca upgrades a previously chosen c. NINE-CASE-MAP.md records the five remaining initial branch migrations and the pending final common-selection assembly.

There is no new mathematical supplier missing for these three branches in the inspected production data. The remaining uncertainty is independent source/API review and actual elaboration/fresh audit. This owner depends on the still-uncompiled f0ca owner, so it cannot be treated as an independent production-only or accepted import.

## Verification

Complete current production/historical source bytes and exact primary API pins are recorded in PROVENANCE.json. The new owner was read in full, its exact historical reverse and nine current-production erasure checks passed, and native Python rehashed the saved source. Only source text/hash/inventory checks were run.

No Lean/Lake/compiler, workflow, manifest, source checkout, selected datum or blueprint/paper mutation was performed. The peer checkout was read-only; all local writes are in the isolated /tmp candidate directory.
