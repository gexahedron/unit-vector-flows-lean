# Independent second review: local ordinary compactification

**Verdict: PASS, as a direct mathematical application with the original prerequisites preserved.**

Reviewer: `blueprint_audit`; 11 December 2026. Repository baseline audited against `bb4df67c3a8c4d4aa726b09c281c45eec1db7e19`. This independently reviews the complete `local-topological-reductions-review.md`, the declarations cited below, and the current ordinary-compactification and collar-convergence additions to `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`. It does not claim a compiled Lean declaration for the entire final local compactification application. No repository files were edited by this review.

The reduction of `ordinary-low-dimensional-compactification` is justified. The earlier objection about selecting a new critical cap is withdrawn: the critical cap is already part of the BASELINE initial selection. The earlier absent direction from an arbitrary concentrating source to its assigned native disc building is now supplied using its original moving centers and all native convergence clauses. This direction is not obtained by reversing disc-native convergence, or by applying the fixed-center raw-correction theorem to a different source.

## 1. The original selected packet supplies the critical cap

I checked baseline `varying-vertex-data.evidence` and `mixed-regularity--selected-weight.evidence` with `git show bb4df67:blueprint/milestones.json`. Both already extract the datum-independent `kappaCritical` from `exists_trineHeight_family_uniform_indexTwo_concentration_alternative` before choosing F, then pass `min(originalBeta,kappaCritical)` to the original arbitrary-cap selector.

`JainFirst/Unconditional/NativeTrineIndexTwoBreaking/Check.lean`, `original_selector_retains_fixed_input`, quantifies over the external positive beta before returning delta, F and aL. It returns the original packet, its unchanged weight, local index system, relative-chain law, original ordinary/base conclusions, original gap/hAcc/hOff, and a retained input literally equal to that tuple. No later smaller weight or new datum is required. The superseded cap objection in my earlier local-reductions review is not a remaining gap.

## 2. The same extracted one-level chain has full index two

The critical-alternative theorem does not print the one-level index-two certificate in its public conclusion, but that certificate follows on its SAME output BrokenStrip b.

`JainFirst/Pairwise/NativeBaseStageLimitingIndexLocal.lean`, `LocalIndexSystem`, supplies transport, certified tails and the actual full native-index witness for every original strip, hence for every b.level. `JainFirst/Pairwise/NativeBaseStageRelativeEnergyMaslov.lean`, `LocalRelativeChainEnergyIndexAt`, quantifies over any nonempty matched chain and its actual certified index witnesses. Apply the retained law to the original source u 0 with its full index two and this very b. The original BrokenStrip endpoint fields discharge the chain matching, and `b.energy = (u 0).energy` gives

    0 = pi * (2 - sum_i K.localSystem.index (b.level i)).

Since pi is nonzero, the index sum is two. For one level its same actual index is two. For two nonstationary levels, their positive indices are both one, consistently with the alternative's isolation conclusion. This requires only finite-sum algebra and integer-to-real injectivity. It neither identifies b with another selected profile family nor reruns extraction. `NativeTrineIndexTwoBreaking/Profiles.lean`, `source_energy_and_nonstationarity`, exhibits the exact retained relative-law interface used here.

## 3. The arbitrary concentrating sequence retains its exact source

`JainFirst/Pairwise/TrineHeightCriticalDiscConfiguration.lean` supplies a `TrineHeightCriticalDiscConfiguration` for the original source u, with original profile subsequence s and root translations c, and the physical witness's strict subsequence k, centers a_n, positive scales e_n and disc d. The profile is stationary off its single boundary concentration point z0. Source energy is exactly 2*pi; d has area 2*pi, native Maslov index two and its original marked attachment. Its source_class field is eventual equality for the ORIGINAL UNSHIFTED source u(s(k(n))), not a recentered or replacement source.

Use the same source configurations along s composed with k, root shifts c(k(n)), disc shifts c(k(n)) + Re(a_n), and native disc widths pi * e_n. Both subsequences are strict. Their relative center tends to Re(z0), and their positive width tends to zero. No small-shift recentering lemma is needed.

The source endpoint equality, original mark 1 and boundary side construct the actual full face via `DiscFaceBuildings.bubbleOfData`. Its representative can be the original marked d. The frozen boundary structure is retyped using the selected F.roundBoundary, with the disc map unchanged. `DiscFaceBuildings.faceData_mk` identifies this representative building with the assigned face. The original full signed class places it in the fixed class B.

## 4. All eleven native convergence clauses have sources

The following table follows the conjunction order in `JainFirst/NativeInterface/V2/Boundary.lean`, `ParametrizedConverges`. Every entry uses the gauges and source just specified.

| Native clause | Exact source or direct deduction |
| --- | --- |
| 1. All-chart map convergence at both vertices | Root: `NativeSelectedStripProfile.compact_mass` tends to the zero stationary density on compact half-balls off z0. Translation of density and monotonicity from open to closed half-balls give `WindowEnergySmall eta` for the original shifted source at every positive eta. The existing profile C0 limit plus `NativeTrineEquationPassage.retained_principalEquationPassage`, `PuncturedLevels.principalJetBridge`, `DiscRawFullConvergence.root_node_avoid` and `puncturedVertexMapClause` give the original root map clause. Disc: `DiscVertexMapClauses.discVertexClauses_trine` directly accepts the physical witness for the shifted source and returns the original moving-center disc clause. |
| 2. Eventual compact-domain membership | `DiscFaceBuildings.faceData_gaugeClauses`, with the original root/disc shifts and pi*e_n. |
| 3. Smooth convergence of every derivative at both vertices | The disc theorem in clause 1 returns this clause as well. The root uses its all-order punctured jets and `DiscVertexMapClauses.smoothClauseAt_of_allChartMapConverges`, exactly as in the accepted raw convergence assembly. |
| 4. Both node-collapse directions | The same `faceData_gaugeClauses`; its relative-center hypothesis is precisely Re(a_n) tending to Re(z0). |
| 5. Eventual affine-domain membership | The same `faceData_gaugeClauses`. |
| 6. Breaking-node collapse | The same generic gauge theorem; vacuous for the original two-vertex nodal disc building. |
| 7. Inherited full ends: injection, exhaustion and puncture convergence | The same `faceData_gaugeClauses`, retaining the original full chord paths. |
| 8. Boundary-side labels | The same `faceData_gaugeClauses`, for the actual original Boolean side, not a side chosen from an enlarged label carrier. |
| 9. All-order equation convergence at both vertices | Root: generic `EquationData.levelGaugeDataConverges (F.data aL)`, with `NativeRetainedUnaryGeometry.Trine.markedStripData`. Disc: generic `DiscWindowData.discWindowDataConverges` plus `boundaryWindowsCollapse` for the moving centers and pi*e_n; `Trine.lower_structure`/`upper_structure` supplies the actual frozen boundary structure. The closed-disc-minus-mark locus has the existing unique-derivative property. No ordinary-stage-only wrapper is needed. |
| 10. Total energy convergence | `Trine.readback` preserves the literal source energy. `C.profile.source_energy`, `C.area` and `faceParametrized_energy` make both sides exactly 2*pi. This is a constant limit. |
| 11. Eventual equality of the FULL signed labelled class | `C.source_class`, `Trine.readback`/`class_transport`, `trineNativeBoundaryClosedClass_false_val` or `_true_val`, and `faceParametrized_class`. The stationary root has class zero. This uses actual full class conservation, not an inference from energy or area. |

The generic `DiscGaugeClauses.parametrizedConverges_discBuilding` and `parametrizedConverges_iff_gaugeClauses` accept precisely these moving gauges. Their remaining inputs are map, smooth, equation, energy and class, all accounted for above. `faceData_mk` then gives FullConverges to the SAME assigned face.

The root small-energy step is an elementary consequence of an existing compact-mass convergence statement, followed by the already proved equation-passage/jet theorem. It does not assert a new analytic regularity theorem. In particular, one must not substitute a fixed-center `PhysicalFaceSequence.fullConverges` application: that shape would impose an unnecessary recentering adapter.

## 5. The final topology theorem has no unaccounted hypothesis

`JainFirst/Unconditional/Gluing/CollarAssembly.lean`, `FaceCollars.exists_compactification`, takes exactly finite faces, a Lindelof interior, local open-real charts, the interior native convergence equivalence, the every-collar-tail boundary equivalence, designated limit uniqueness, and a strict native-convergent subsequence for every interior sequence. It concludes compact Hausdorff first-countable half-line manifold structure on the SAME I + F, with the original open dense interior, boundary exactly F, and the exact native sequential convergence relation.

The original retained stratum homeomorphism and `NativeInterface.V2.stripModuli_subtype_lindelof` supply Lindelofness. `exists_isOpenEmbedding_real_of_locallyReal` supplies charts directly from the definition of OneDimensionalPolygons. The accepted boundary/interior identity, finite tagged faces, face-building injectivity and `trine_nativeConv_uniqueness` apply on these carriers. The original collar producers and the preserved parameter/full-convergence deduction supply every-tail equivalence. Section 2 and the no-concentration chain convergence supply the interior/two-level cases; sections 3-4 supply the arbitrary concentrating case. No arbitrary-building exhaustion or rejected CompactificationFibreAcceptance is used.

## 6. Preservation requirements and net effect

Preserve all seven original needs of ordinary-low-dimensional-compactification, recursively expanding the retired parameter/full-convergence and raw-disc applications. Preserve their entire original dependency cones. In particular, disc physical jets, quantitative disc coverage, slice normalization/inverse coordinates, proper-ray construction and all other unfinished analytic producers remain unfinished and required.

The raw-disc conditional application's separate full signed labelled class input must remain explicit in every inheriting consumer binding. It is not discharged by physical jets or by this compactness argument. The same-source full class statement in the arbitrary-extraction branch is a different existing theorem with a different source.

With these preservation conditions, this ordinary-compaction application adds no replacement mathematical obligation. Together with the independently reviewed raw-disc and parameter-convergence applications, the topological review supports exactly two fewer Open nodes and one fewer Conditional node. It does not change the statuses of surviving producer nodes and does not itself claim additional Lean completion.

## 7. Paper wording

The current new ordinary-compactification paragraphs are mathematically consistent with this source review. The new proper-ray paragraph correctly uses quantitative old-scale coverage, exact strict-tail image equality and the NEW ray's injectivity; it does not assume old physical-scale injectivity.

One useful precision edit is to replace “their relative centre tends to Re z0 and the disc width tends to zero” with “their relative centre tends to Re z0 and the native disc-window width pi*epsilon_n tends to zero.” This records the normalization used by the actual boundary-window gauge and prevents epsilon from being mistaken for the native width. If pi is intentionally suppressed in paper coordinates, explicitly say the native width is pi times the physical scale. This is a notation clarification, not a missing hypothesis.

A second optional precision edit is to say “the eventual equality of the full signed relative class with the disc class,” because that is the extracted theorem's exact statement; eventual equality suffices for stable convergence and the fixed class fibre. No other mathematical correction is needed in the reviewed ordinary paragraphs.
