# Preliminary independent compiled-contract review: frozen junction batch

**Contract assessment: PASS for the complete incremental compiled types. Build acceptance: PENDING.**

This review concerns exactly source commit fba7361aac2ed61e3e287ee32f134e4ff77da211, hosted run48622561105/job149424512211. That run failed its warning gate and did not execute the mandatory fresh audit phase. Its incremental declarations must not be presented as a successful fresh build.

## Evidence read and independently checked

I fetched and read the complete31-public-type packet da40270c3223752bc84e59e526a6e8d0fac6b820, the extra exported actual-origin record313e9c045c8de1fff6faf935566e028257cec4ec, the audit source251fa51b654beaa9a3cd7f48d4039135a355eee8 and manifest e057aa581cc71e7452146b925d94c9a0b31a1b8e. I then independently fetched all four raw parts through manifest181e97b9a8b0e1dcf8aa007b5fe3cbced625073d and reconstructed the complete log in ordinal order, preserving its initial BOM and every character.

The packet records full raw Git identity fb430c23daf495da5e97ff0531ae82ac68e2369f, SHA256 baf4f83879d963a010885f40f65be77cf48e085e843136740af64826c11359cf,669664 UTF-8 bytes. The reconstruction has exactly654930 UTF-16 code units and2320 lines, matching the raw manifest. I independently parsed31 PUBLIC,268 AXIOMS,0 CONTRACT,15 ORIGIN and1 TOTAL records from that raw log. Every public name, complete type, actual owner and exact fingerprint matches its PUBLIC packet and corresponding actual-origin AXIOMS row. All32 exported records are theorem kind; I reviewed every exported complete type, including the sole extra private generated strip identity. All268 actual-origin names are unique, all owner counts match, every type is fully rendered, and every recursively reported axiom lies in the permitted three-element set.

I independently read every complete public proposition, including all hypotheses, dependent record parameters, selected clocks and conclusions. I mechanically verified:
* exactly31 distinct required public names, all theorem kind, with names/modules/order exactly equal to the audit's required table;
* exactly15 owner modules, in exact agreement with the manifest and origin records;
* every rendered public type has no ellipsis, and every fingerprint is retained as an exact decimal string;
* origin totals sum to268 declarations,237 private names,32 exported names and31 required public theorems;
* no required definition or inductive contract exists in this batch (CONTRACT rows=0).

The audit code checks actual module indices using getModuleIdxFor?, not declaration-name prefixes. It directly imports all15 origins both publicly and with import-all, checks each required head's actual owner/kind/export status, rejects open elaborated types, prints complete types, and recursively checks axioms of every actual-origin declaration against exactly propext, Classical.choice and Quot.sound. The reported recursive union for every origin and the total is precisely those three. Full fresh-phase execution and source/artifact binding still require the final evidence gate.

The32nd exported declaration is the private generated theorem
  _private.JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscFenceSources.0.JainFirst.StripCompactness.complexStrip.eq_1
with full type
  JainFirst.StripCompactness.complexStrip = {z : ℂ | z.im ∈ Set.Icc 0 1}
and fingerprint3650465892. It is an exported theorem, not a new definition or hidden analytic input. Its private/exported flags overlap, which explains why237+32 exceeds268 by one. Its recursive axioms are the same three. The identity agrees with the literal original closed complex strip; no additional definition body contract is needed for this theorem.

## Complete public contract ledger

The full lossless propositions remain in the cited packet. This ledger records the independently assessed meaning and exact compiled type fingerprint of each head.

| # | Public head (within the stated Continuation namespace) | Type fingerprint | Contract assessment |
|---|---|---|---|
| 1 | NativeForestNearestRows.graph_leaf_pair_distant | 381182293 | Actual graph leaves in the same nearest forest are distant; leaf predicates are recorded-parent predicates, not empty exceptional sets. |
| 2 | NativeForestNearestRows.eventually_disjoint_fixed_graph_leaf_tests | 989870419 | One eventual tail separates every pair of fixed bounded complex and physical tests at those graph leaves; no growing-test conclusion. |
| 3 | cylindrical_selected_boundary_readout_all_marks_of_zero_clean_rings | 3984860674 | All marks of the supplied original signed readout equal its outer endpoint from zero-ring tests on every strict intermediate scale. |
| 4 | cylindrical_actual_packed_disc_readout_all_marks | 2430808728 | Original maximality and actual graph/trace data discharge those ring inputs for the supplied same C, tau and readout; all marks equal the literal supplied parent map value. |
| 5 | exists_signed_boundary_common_native_clean_lenses_with_sources | 2437881154 | Retains exact physical old-chart roles and signed finite-set membership (inserted zero or transformed actual old source), on one strict selection. |
| 6 | PhysicalAffinePacking.exists_cylindrical_packed_disc_ordered_native_fences_with_sources | 1793374869 | Constructs the actual same-edge ordered packet C with its own points/roles and exact C.F membership. |
| 7 | NativeForestNearestRows.direct_siblings_not_native_ancestor | 1071714388 | Actual direct siblings, even at different sites, cannot be nested native ancestors. |
| 8 | NativeForestNearestRows.direct_child_path_of_intrusive_parent_lens | 1787199520 | An intrusive small chart in a strict parent lens has an original-clock upward path to a direct child at that same q. |
| 9 | NativeForestNearestRows.nearest_direct_child_probe_excludes_intrusive_lens_point | 956015576 | All-direct-child nearest comparisons exclude a nonzero intrusive lens point; no coverage or sibling non-ancestry premise remains. |
| 10 | CylindricalPackedDiscOrderedFences.nearest_direct_child_probe_avoids_occupied_exceptions | 4150310185 | Same C and exact source provenance exclude occupied signed exceptions for a nonzero nearest probe limit. |
| 11 | cylindrical_actual_packed_disc_nearest_occupied_probe_limit | 3685581552 | Original occupied disc probes converge to the literal same parent map value on the supplied clock; no new selector or target-image premise. |
| 12 | exists_boundary_neck_whole_mark_control | 1979464699 | Existing boundary shell/localization theorem turns small padded area and one outer anchor into whole half-annulus image control. |
| 13 | exists_open_boundary_graph_neck_whole_mark_control | 1926888366 | Open graph version uses actual tameness on an open neighborhood, the genuine PDE and literal trace, without global target tameness. |
| 14 | exists_original_native_signed_neck_whole_mark_control | 3182255701 | Native signed version preserves the actual gauge/source, integrability, geometric-volume-plus-native-mass input and outer graph anchor. |
| 15 | cylindrical_selected_vacant_half_annuli_whole_mark | 3105367464 | Zero native ring tests at every strict intermediate scale imply whole vacant half-annulus image control for each fixed cut pair, eventually. |
| 16 | cylindrical_selected_ordered_vacant_half_annuli_whole_mark | 553995824 | The same supplied ordered readout provides each gap's outer mark and anchor; whole gap image control keeps that readout. |
| 17 | cylindrical_actual_packed_disc_vacant_probe_limit | 1286181954 | Original maximality plus the same C/readout give the literal original vacant-probe parent limit; no nearest or exception-source premise is required for a strict gap. |
| 18 | radial_probe_band_or_gap | 2414682987 | Finite radial classification yields an internal comparable band or an adjacent strict gap under the two endpoint ratios; ordering is not assumed. |
| 19 | exists_strict_radial_probe_band_or_gap | 2938273562 | One common strict refinement preserves the actual width functions and probe while selecting that radial alternative. |
| 20 | NativeForestNearestRows.exists_original_refinement | 3043906999 | Refining the original packing retains root equality, payload HEq, literal parent equality, and nearest rows. |
| 21 | OriginalRescaledMatchedBubbleTrees.exists_original_nearest_refinement | 1631904556 | The same transport retains the original matched tree/readback record and its actual parent function. |
| 22 | exists_strict_nearest_finite_probe | 38578914 | A fixed nearest member exists on a strict subsequence of any nonempty finite metric family, with comparisons against the entire family. |
| 23 | MatchedNativeBubbleForest.exists_strict_nearest_direct_child_probe | 3821586737 | The actual family consists of every recorded direct child at fixed(parent,q), including plane children; no type-restricted subfamily. |
| 24 | exists_strict_complex_limit_of_norm | 2850412191 | Positive limiting norm gives a strict convergent complex direction with exactly that nonzero norm. |
| 25 | exists_strict_occupied_complex_probe_limit | 1810721407 | Comparability to the same positive occupied width gives a nonzero complex direction on a strict subsequence. |
| 26 | cylindrical_actual_packed_mixed_zero_site_with_sources | 1241375127 | Actual zero-height mixed geometry retains the same clearance site Z, physical old sources, exact transformed signed finite set and fences. |
| 27 | NativePackedMixedZeroSite.nearest_direct_child_probe_avoids_clearance_exceptions | 1139343927 | Raw nonzero nearest clearance direction excludes the transformed finite set; its signed transformed value may equal zero. |
| 28 | cylindrical_actual_packed_mixed_clearance_locally_uniform_with_sources | 3375645347 | One actual mixed site/readout has TLU to one middle constant on HP minus its exact finite sources, including the boundary; parent identification is not asserted here. |
| 29 | native_lower_exterior_radius_le | 3604891163 | The full lower rectangle exterior implies the physical radius bound, with explicit cut-height in[0,1] and original strip membership. |
| 30 | native_upper_exterior_radius_le | 1540316591 | The full upper rectangle exterior gives the analogous seam-inclusive radius bound about s+i. |
| 31 | original_boundary_probe_endpoint_ratios_from_slow_cuts | 1474317489 | Actual slow growing boundary cuts yield positive probe distance, child-scale/distance→0 and distance/parent-scale→0 on the same supplied strict clock. |

## Quantifier and fidelity findings

The generic clean-ring inputs retain the essential order: every strict selector and every positive strict-intermediate width tending to zero has a further strict selector with the actual physical ring contained in the original strip and its original native density mass tending to zero. No one-scale test is substituted for that uniform-in-selection requirement. The actual same-disc consumers retain the original maximality, actual map record, graph geometry, gauge, traces, confinement and closure data that discharge those generic inputs.

Whole vacant-annulus image control has the correct conclusion:
  for each target neighborhood, there exist cut thresholds A0,b0; for every fixed A≥A0 and0<b<b0, eventually the full annulus image lies in that neighborhood.
The tail may depend on A and b. It is not a single tail uniform over all cuts. The native analytic helper includes geometric source volume plus native mass and an outer anchor before applying the existing shell/power localization. The compiled contracts do not infer small diameter from small mass alone on an annulus of diverging modulus.

All occupied/provenance consumers use the same supplied C or Z, original centers/scales, actual finite old-source roles, and the same original selection. A finite set's minimality is not asserted for an arbitrary packet. The nearest comparisons range over all actual direct children at the fixed recorded(parent,q), including plane children of a disc parent. Original ancestor/path recovery is not replaced by a limit that holds only after a new selector.

Mixed clearance keeps the distinction between the raw nonzero physical direction and the transformed signed direction, which may be zero. The exact source set excludes only actual transformed old sources; zero is not unconditionally removed from the signed clean domain. The TLU theorem's middle constant belongs to the actual compact target and graph boundary label. Its compiled conclusion stops at that middle constant, as intended: identification with the parent mark is a separate later draft.

The two rectangle radius bounds expressly require cut height aR∈[0,1] and original strip membership. The actual slow-cut consumer derives the needed shrinking physical height from the original anchor and the supplied relative slow-radius limit. Full rectangle exteriors include seams; no statement silently uses avoidance of an old trimmed core in place of avoidance of the entire cut.

No compiled public proposition in this batch assumes the desired final class identity, a small target image of a residual junction, a PDE for a patched complement, or an empty attachment list for the original tree. Generic analytic heads do state their genuine PDE/trace/compactness inputs, while the actual original-map consumers retain the appropriate supplied producer data. The batch proves local neck/provenance/refinement results; it does not itself contain a full PolygonClass forest-conservation theorem.

## Per-origin compiled inventory

| Owner | Actual declarations | Private names | Exported names | Required public heads |
|---|---:|---:|---:|---:|
| OriginalGraphLeafFootprintSeparation | 2 | 0 | 2 | 2 |
| OriginalMovingDiscReadoutMarks | 38 | 36 | 2 | 2 |
| OriginalInternalDiscFenceSources | 10 | 8 | 3 | 2 |
| OriginalInternalNearestProbeGeometry | 10 | 7 | 3 | 3 |
| OriginalInternalDiscOccupiedLimit | 39 | 37 | 2 | 2 |
| OriginalNativeBoundaryNeckWholeMark | 12 | 9 | 3 | 3 |
| OriginalMovingVacantWholeMark | 37 | 35 | 2 | 2 |
| OriginalInternalDiscVacantLimit | 36 | 35 | 1 | 1 |
| OriginalProbeRadialClassification | 7 | 5 | 2 | 2 |
| OriginalForestNearestRefinement | 2 | 0 | 2 | 2 |
| OriginalProbeSelection | 5 | 1 | 4 | 4 |
| OriginalMixedClearanceSources | 23 | 22 | 1 | 1 |
| OriginalMixedClearanceProbeGeometry | 6 | 5 | 1 | 1 |
| OriginalMixedClearanceUniform | 31 | 30 | 1 | 1 |
| OriginalGrowingCutProbeGeometry | 10 | 7 | 3 | 3 |
| Total |268|237|32|31|

## Outstanding acceptance gate

The complete raw log shows the sole warning at OriginalInternalDiscVacantLimit.lean:133:21: the Rmark binder is not explicitly referenced, followed by build failure under lake --no-ansi --wfail. No fresh owner/audit execution follows that failed incremental build. I independently verified its proposed35da004e6ccfe7963e02013f5e25e3aa2f4ce3a3→ead647a338fea3deaaaf96c7a2938147da9945bc correction as exactly one inserted underscore, with every other source byte and guard unchanged; receipt d7b0d27cdc7044419e0ce4f8eadc3687918c9979. This preserves the universally quantified readout premise and the proof's use of its locally introduced readout.

Final acceptance must bind the corrected committed source, a successful strict build, and the actual fresh-phase complete public/actual-origin records. Compare all public propositions and the extra exported strip identity against this preliminary packet, allowing only the verified bound-variable alpha-renaming where applicable. This report does not waive that gate or mark the full continuation-maps--level-class-conservation action complete.
