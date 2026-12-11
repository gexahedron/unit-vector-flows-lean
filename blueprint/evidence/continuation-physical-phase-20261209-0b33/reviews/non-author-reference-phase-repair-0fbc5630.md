# Independent non-author review: ReferencePhase repair at 0fbc5630

Date: 2026-12-09 UTC  
Reviewer: final_contract_review, independent of the source author  
Decision: **GO at source level for this exact one-file repair.** Fresh hosted elaboration and full runtime, transcript, artifact and original-contract acceptance remain pending.

## Exact candidate and preservation

Reviewed [candidate 0fbc56309c966c97167bdef67fca97538cd365c0](https://github.com/gexahedron/unit-vector-flows-lean/commit/0fbc56309c966c97167bdef67fca97538cd365c0):

- Tree: `028f94cc1ea6e159c44ff643aa80d52e8b850a3b`.
- Sole parent: `25f9fa2018f6d182d0d38b7d9b98f9e15faa54ae`.
- Changed path: `JainFirst/Unconditional/ContinuationPhysicalPhase/ReferencePhase.lean`.
- Previous blob: `3d8d9a4718bbedfb115b98dba854fb247c9a068c`.
- Candidate blob: `ff6991a991a512a87ba6aa12d525920748017118`.
- Candidate SHA256: `4a1f6ec3191c16a1f3fbb1423aa3f18f0d74de40969dea4bc86dac4a2cd97221`.

I independently fetched the complete candidate, both Git commits, the failed-run and parent versions of ReferencePhase, and the differing Git subtrees. Exactly one blob changes, retaining mode 100644. Every other path and mode is identical to the parent, including all other implementation modules, audits, manifests, common gates, workflows, configuration, original dependencies and manuscript. No preventive consumer edits are included.

The parent and failed-run ReferencePhase files both have blob `3d8d9a4718bbedfb115b98dba854fb247c9a068c` and independently recomputed SHA256 `fac4805bbfb80c8459366010df8d08985b221ae9179193476014868107ec6cfb`. Reversing the three intended proof-body edits reproduces that complete previous file byte-for-byte.

## Actual diagnostic basis

I read the complete saved [log for run 48371153360, job 148543441973](https://github.com/gexahedron/unit-vector-flows-lean/blob/b95ca002bda4f03fb9eaa29ba9b85e3e1cd98ee7/blueprint/evidence/continuation-physical-phase-20261209-0b33/hosted-integration-48371153360/job.log), blob `1ecf3ca065313b2be3bc04c68cf0b582287a7b5c`, and recomputed SHA256 `873e023181569378532da53da1843804cef5f441e4ad09096d7cfa03adb23360`. It belongs to integration source `d14742d2698a3bfdc7d34728e03b8140388a812e`.

The log records incremental compilation of the previously repaired PhysicalPullback, CompactReference and MovingReference modules. ReferencePhase alone then reports three errors, at the old lines 92, 100 and 107:

1. The proof assembled from `S.map_zero` and `S.compactTube_pullback` has the explicit compactified-map application, while the target retains `stripMap`.
2. The centre-membership goal retains application of the constructed ContinuousMap.
3. The phase-zero goal retains the same ContinuousMap application.

These are the three expressions changed by this patch. The log does not establish a complete strict fresh implementation/audit pass. The saved pack reports build_status failed, complete_fresh_receipts false and audit_inventory_corroborated false. I have not independently reviewed the uploaded archive.

## Proof review

### centre_tube

The new `change` makes the original strip-map evaluation explicit at the pair
`(stripParameter ((z - (a₀, 0)).1), chordParameter ((z - (a₀, 0)).2))`.
It then composes the same `S.map_zero` and `S.compactTube_pullback` certificates at the same shifted point and zero fibre. The final composition with `D.centre z hz` is unchanged.

This does not choose another map, change the shift, strengthen the available centre hypothesis, shrink the physical window or replace the tube. It exposes the original compactified evaluation in the proof target.

### centre_mem and phase_zero

Each existing `simpa only` list gains `ContinuousMap.coe_mk`, with formatting adjusted. I inspected the original `shiftedPhysicalMap` definition in NativeTrinePhysicalPhaseSlicesPhysical: it constructs the continuous map with value `stripMap m (w - (a, 0))`. The added rule exposes precisely the ContinuousMap constructor application shown in both diagnostics. Existing zero-shift simplifications then yield the same centre equality already supplied by `D.centre_tube (D.test_support hz)`.

Both proofs still call the original physical helpers with `D.chart_source` and `D.chart_graph`. They retain the same fixed chart and test.

## Statements and contract data

The complete prefix before centre_tube and the complete suffix beginning with covector_compact_interior are byte-identical to the previous file. The three edited theorem headers are also unchanged. In particular:

- Every OriginalReferencePhase field is preserved, including the same test, support, full-radius chart source, graph certificate, centre law, normalization and intrinsic CotangentBundle smoothness.
- The domain, phase and functional definitions are unchanged.
- The compact-interior support, normalization, nonzero/surjective functional and closed codimension-one kernel statements and proofs are unchanged.
- The literal `StripW1p δ planes 4` source, whole-region pullback, unchanged radius equality, whole-ball plateau comparison and same supplied gauge theorem are unchanged.
- Imports, instances, section variables and all public declaration names are unchanged. No new assumption, declaration, inventory row or audit-count change is introduced.

No mathematical contract mismatch was found in this bounded patch. Actual successful elaboration and the eventual full public-type/body/origin/axiom and artifact review remain separate requirements.

## Reviewer boundary

I authored none of the implementation. I did not edit source, manuscript, gates, manifests or workflows, move active refs, run a compiler or mutate a runtime/cache. This additive report is a source review of the pinned candidate and is not acceptance of the full action or a primary/integration workflow pass.
