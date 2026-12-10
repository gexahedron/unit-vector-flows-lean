# Native composition consumer: source-to-action handoff

This is a read-only source mapping and contribution-manifest proposal. It adds no blueprint action and makes no acceptance or closure claim. The active action remains `continuation-homotopies--composition-preglue`; its current statement, assumptions, original carrier and selected data are retained.

## Contribution scope and exact candidate sources

The proposed existing manifest at `ci/lean/contributions/homotopy-composition-preglue-20261210-9bf8.json` retains its action identifier and one Audit root. Its implementation roots are Generic, Tracks, Selected, Main, NativeFiniteness, SelectedLimits and Application, all within `JainFirst.Unconditional.HomotopyCompositionPreglue`. No peer manifest, standard controller, gate, workflow, source option or blueprint status is changed by this proposal.

| Implementation or audit | Exact Git blob |
|---|---|
| Generic.lean | `0f39ec88113450d4bb8c850d68e0d62434c2cf8d` |
| Tracks.lean | `e458459303718dd7d1df54b309fe720cdb4c3e75` |
| Selected.lean | `8b18948e08a3173d43994f243bafca73e9c96500` |
| Main.lean | `3d65019b2f7aced3c7d1bbf2e0f983d4b86bd1e1` |
| NativeFiniteness.lean | `2ad8e1734b2ab3196261c592d16863226d4ee865` |
| SelectedLimits.lean | `0f00b9bc760f3c97f833a2d82e209ac81f119f75` |
| Application.lean | `d130930c7b1edb43d004dc950f29ffe202669f70` |
| Audit.lean, expanded candidate | `7dc23643ce3f5e6b421de162aec33d153a2e703e` |

The first four implementation blobs are the unchanged source630 implementations. The expanded Audit is a separate candidate; the original source630 Audit remains `76c49c2d79b84642b062d91344f6bba11ace2f81`. The expanded inventory has 54 explicit heads: 26 theorems, 16 definitions or abbreviations, six structures and six constructors. It also enumerates every actual compiler-origin declaration, including generated and private declarations. The required complete pretty/raw types, definition bodies, declaration guards and recursive three-standard-axiom checks remain intact. Independently reviewed stderr emission flushes each unchanged JSON row without retaining it as a logInfo message; it does not reduce required audit work or establish a runtime bound.

## Existing suppliers and current action

At the reviewed post-retirement contract, the action directly needs `continuation-analysis--endpoint-compactness` (Proved), `continuation-maps--index-zero-single-level` (Open), and `continuation-maps--unbroken-limit-convergence` (Open). The following four existing Open suppliers occur in its surviving ancestor closure:

| Short name used below | Existing action | Exact input used by the consumer |
|---|---|---|
| Index attachment | `cylindrical-comparison--actual-index-attachment` | Index of the identical retained fixed-parameter state derivative equals the original geometric index, at the same chart, state, weight, datum, track, full chords and parameter. |
| Energy | `continuation-maps--fixed-index-energy` | One energy bound on the entire original index-zero component fibre, chosen before any sequence. |
| Single level | `continuation-maps--index-zero-single-level` | The one original ordered packet has zero escaping levels and empty concentration set. |
| Unbroken convergence | `continuation-maps--unbroken-limit-convergence` | The same packet's same strict subsequence converges uniformly on the full compactified square to a strip in the identical original index-zero fibre. |

Accepted native regularity, the original same-chart zero homeomorphism, original ordered extraction, endpoint data and full chord finiteness are reused. The retired finite-counts action is not restored or renamed. In particular, no assertion that an arbitrary index is zero follows from regularity alone.

## All 20 added explicit heads

Every head in this table has prefix `JainFirst.Unconditional.HomotopyCompositionPreglue.`. Structure constructors are listed explicitly because they belong to the exhaustive public contract inventory.

| Origin | Head | Kind | Role and existing supplier mapping |
|---|---|---|---|
| NativeFiniteness | `RetainedNativeIndexAt` | definition | Retains every original NativeRegularAt clause and appends the identical represented derivative's index. Its selected witness is supplied from accepted regularity plus Index attachment. |
| NativeFiniteness | `exists_native_isolating_neighborhood` | theorem | Applies generic index-zero Fredholm isolation and the original native zero homeomorphism to obtain an open neighborhood in the original full-square map space. It creates no isolation supplier. |
| NativeFiniteness | `finite_native_indexZero_fibre` | theorem | Proves the complete fibre finite by an injective-sequence contradiction using native isolation and full-subtype subsequential convergence. The latter is an intermediate argument assembled by SelectedLimits, not a new selected input. |
| SelectedLimits | `SelectedOrderedThresholds` | structure | Retains the accepted original positive extraction thresholds and the full extraction theorem for every chord pair, bounded sequence and energy budget. |
| SelectedLimits | `SelectedOrderedThresholds.mk` | constructor | Packages exactly those original thresholds and extraction proof. |
| SelectedLimits | `selectedOrderedThresholds` | definition | Chooses thresholds internally from the already proved retained cylindrical ordered-level theorem, before chords and sequences. |
| SelectedLimits | `SelectedOrderedPacket` | structure | Retains the entire same original extraction: level count, family, refinement, concentration set, central map, count bound, central-level property, full energy budget and residual mass. |
| SelectedLimits | `SelectedOrderedPacket.mk` | constructor | Packages those actual extraction fields without changing the subsequence or endpoints. |
| SelectedLimits | `selectedOrderedPacket` | definition | Chooses one complete packet from the original extraction on the supplied full native sequence and energy bound. |
| SelectedLimits | `SelectedIndexZeroSingleLevel` | definition | Types the exact Single level conclusion on that same selected packet; no finite sample or substitute packet. |
| SelectedLimits | `SelectedIndexZeroUnbrokenConvergence` | definition | Types the exact Unbroken convergence conclusion on that same packet and subsequence, into the identical full index-zero subtype. |
| SelectedLimits | `selected_indexZero_subsequence` | theorem | Combines Energy, Single level and Unbroken convergence with original extraction to construct strict full-subtype subsequential convergence. |
| Application | `OriginalRegularIndexAt` | definition | Compares the Index attachment with the one chart and state chosen from the actual original regularity witness. |
| Application | `retainedNativeIndexAt_of_original_index` | theorem | Converts accepted regularity and its same-witness Index attachment into the complete retained witness used by native isolation. |
| Application | `oppositeCompositionInput` | definition | Reuses the proved opposite-track endpoint identity, changing only a chord membership proof; its full path is unchanged. |
| Application | `oppositeCompositionOutput` | definition | Performs the analogous proof-only transport of the middle full chord. |
| Application | `OriginalSelectedFibreInputs` | structure | Groups accepted original regularity and all four surviving supplier conclusions for one complete component fibre at the same parameter, common weight and canonical branes. Index agreement covers every native strip. |
| Application | `OriginalSelectedFibreInputs.mk` | constructor | Packages exactly those original inputs; it contains no Finite, compactness or isolation field. |
| Application | `OriginalSelectedFibreInputs.finite` | theorem | Assembles the same-extraction limit theorem and native isolation to derive finiteness of the complete original geometric-index-zero component fibre. |
| Application | `exists_uniformSelectedPreglues_of_original_limits` | theorem | Derives both original component-fibre Finite premises and applies the unchanged literal-splice uniform theorem. One threshold precedes all full chord triples, zero-index pairs and later neck parameters. This is the selected consumer for the original composition-preglue action. |

The final theorem retains Kleft, Kright, cLeft, cRight, the common original Fredholm weight and selected retained datum. It specializes to the caller's original geometric index functions with full-fibre same-operator equality. Opposite-direction chord conversion changes only endpoint membership proofs. It introduces no relative phase, new weight, replacement topology, finite cutoff or independently chosen chart.

## Checkpoint and validation boundary

The four original implementation modules have clean qualified diagnostics and passed the earlier standard incremental build. NativeFiniteness blob2ad8 passed the unchanged strict gate with a more restrictive 3072 MiB Lean cap: exit0, 39.32 seconds, stable qualified inputs, empty compiler log and six output facets. Its recorded child peak, including preflight, was 2,286,724 KiB. These facts are diagnostic evidence, not final fresh/Audit acceptance.

SelectedLimits0f00, Applicationd130 and expanded Audit7dc have independent source review, but no successful compiler or exhaustive emitted-audit result is asserted here. The original source630 standard run remains a separate unchanged run. The new exact contribution must still pass the required standard fresh checks and independent executed-audit/contract review before any blueprint promotion.

The read-only API scan identifies one ordinary elaboration risk, without changing source: `apply finite_native_indexZero_fibre index` in the Application finiteness proof leaves Z, the weight and canonical branes determined by its later witness argument. If Lean demands unresolved class instances early, the faithful repair is to provide those existing explicit arguments (especially `Z := Z`). There is no identified mathematical mismatch or reason to add a hypothesis. The previously observed dependent-local-notation problem is already avoided at all new variable-command sites.

## Latest-main compatibility observed during this handoff

The complete GitHub compare from `f2f858fc694796e90d930def19daf7d940044472` to `13c29c8c9b0a1e640124e35d07032774952cd8a3` reports four commits and 57 changed paths, below the API file cap. It includes `d1cf2d300aa274b477404feb7015d54a418ae919`, the compact-path-arcs acceptance, followed by compact-escape evidence publication. No Lean source, Lake/toolchain input, contribution manifest, tool, workflow or gate path changes in this comparison.

The peer compact-path-arcs action is now Proved; the published counts are 612 Formalized, 111 Open and 10 Conditional across 733 actions. This preparation changes none of them. A later actual render must start from the then-current main metadata, retain all peer evidence and retired-action reductions, and recompute rather than overwrite those counts. The historical540 hydration and earlier pending finite-counts-based render are recovery material only.
