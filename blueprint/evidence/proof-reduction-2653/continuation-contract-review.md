# Relative continuation contract and completed source audit

Review date: 10 December 2026. Pinned main: `717b24503cb7d36351ad7780c12c8680666de581`.

## Decision and exact scope

Accept the four existing constructions below after correcting the relative parameter-family contract. Discharge the five downstream conditional applications whose sole extra premise is that same family representation. This changes four Open actions to Proved and five Conditional actions to Proved, without adding an action or changing a dependency. The net change of this review alone is **Open −4, Conditional −5, Proved +9, total 0**.

The accompanying `continuation-migration.json` contains every complete original record and each exact patch. Historical reviews remain unchanged. The new acceptance combines a fresh mathematical contract review and current source-identity checks with the already accepted strict compiler and exhaustive axiom evidence; it does not claim a new Lean execution.

## The corrected geometric family

The manuscript's inverse-homotopy parameter is a nonnegative neck length. At zero neck the datum is the original autonomous identity. At the broken infinite-neck end, its two recentered windows limit to the two original selected comparisons in their original order. A one-way comparison is not also a finite boundary face of this parameter interval.

The former parameter-data record demanded both the identity and the selected one-way comparisons as finite boundary data, in addition to the selected comparisons at the infinite broken end. That extra finite-face demand is absent from the manuscript's construction and from its proof of the inverse identity. It was also the explicit reason the existing fully checked source constructions had been withheld from the active action.

The corrected action retains the actual moving family
`translatedData Kfirst.family Ksecond.family bfirst bsecond T c`,
where `T >= 0` and `c : HilbertParameters × HilbertParameters`. It retains the literal `lowerTrack`, fixed upper brane, complete chord paths, both original selected base parameters, original datum and packet weight. The compact round trips use the existing `selectedCompactRelativeData` with the supplied original forward and reverse families and parameters. The auxiliary central-support `selectedData` construction is not substituted for the moving two-parameter producer.

The identity is literal for every relative parameter at zero neck. Both autonomous tails, boundary structures and support restrictions are retained. The recentered windows converge in all local jets to the same selected comparisons; the relative additions vanish at zero and decay at the broken end. No selected comparison is reselected, and no new comparison or adapter must be formalized.

This is a construction of the permitted family. A single global regular relative parameter, its weighted joint sections and Fredholm-index attachment, compactification, recovery collars and counted inverse identity remain separate actions. In particular `continuation-analysis--parameter-regularity` remains Open. Its obsolete phrase “already fixed K boundary faces” is changed to the fixed identity at zero and original selected K limits at infinite neck, keeping all support and global selection requirements.

## Four completed constructions

| Action | Exact existing result and acceptance reason |
| --- | --- |
| `continuation-analysis--parameter-data` | `NativeRelativeContinuationMoving.translatedData`, its zero-neck, exact-tail, smoothness, recentered-window and jet theorems, and the matching track readbacks construct the corrected family. The compact selected relative family has its own same-member window, structure and jet readbacks. |
| `continuation-homotopies--parameter-confinement` | `translatedData_uniform_confinement` quantifies one original buffered compact planar window before every nonnegative neck, both relative parameters, complete chord pair and native strip. The proof derives the boundary and chord bounds and the exterior split/zero-vector-field conditions. It assumes neither confinement nor an energy bound. |
| `cylindrical-continuation-energy--fixed-boundary-collar` | The accepted literal full-product collar is attached to the same strip and retains every compact coordinate. The sewn square retains the complete original strip and both full chord paths on its original half. The physical band is smooth and satisfies the actual finite-cut signed-area identity and uniform 3M selected / 4M relative allowance. The relative adapter already uses the literal `translatedData` family. |
| `cylindrical-continuation-energy--analytic-correction-bound` | `exists_selected_translatedData_analytic_correction_bound_on_ball`, `exists_selected_family_analytic_correction_bound_on_ball`, and `selectedCompactRelativeData_exists_uniform_correction_bound` give one bound on the ordered end-integral difference minus integrated curvature, before all nonnegative necks and all relative parameters in the prescribed ball. The full endpoint paths and original selected producers are retained. |

The analytic bound includes overlapping translated cores and zero neck. It does not infer compactness of an infinite-dimensional parameter ball. Its proof uses the actual family and the available confinement/window estimates; no geometric area, regularity, index or final continuation-energy conclusion is supplied as a premise.

The collar statement is unchanged. Its former blocker was solely the original family representation, as recorded in `continuation-boundary-collar/acceptance.json` and the associated status boundary. The corrected parent selects exactly the existing producer to which this accepted collar theorem applies.

## Five inherited conditions discharged

All five records explicitly say that their own construction is complete. Their `conditionalOn` fields carry only the original selected-family representation, directly or through the indicated consumer. Their original statements, needs, selected objects, charts and cuts remain unchanged.

| Action | Immediate carrier of the former condition | Existing actual-family conclusion |
| --- | --- | --- |
| `cylindrical-continuation-energy--endpoint-caps` | fixed-boundary-collar | Complete sewn caps and a common transverse flattening attach to the same collared square. The actual negative-cap + window − positive-cap chain has full-path seam cancellation. |
| `cylindrical-continuation-energy--class-identification` | fixed-boundary-collar | The eventual capped-window class equals the whole collared class plus the explicit positive-end correction minus the negative-end correction. The full endpoint paths and endpoint clocks control cancellation. |
| `cylindrical-continuation-energy--collared-maslov` | class-identification | The geometric Maslov character of the actual full-product closed difference uses the native embedded tangent readbacks and is preserved by the same caps at independent sufficiently late cuts. This is not the analytic Fredholm-index theorem. |
| `cylindrical-continuation-energy--equal-end-area-degree` | class-identification | The physical pairing of the same original collared or retained capped class difference is 2π times its existing graph-degree difference. |
| `cylindrical-continuation-energy--endpoint-area-bound` | endpoint-caps | The signed chain integral minus the original finite strip-plus-collar area equals the exact cap-area correction. It tends to zero; any positive allowance is fixed before necks, both relative parameters and solutions, while the sufficiently late cut may depend on the solution. |

The actual relative application theorems inspected are:

- `selectedRelativeContinuation_actualCappedWindows_of_originalPacketWeight`;
- `selectedRelativeContinuation_endpointCorrection_of_originalPacketWeight`;
- `selectedRelativeContinuation_collaredClassIdentification_of_originalPacketWeight`;
- `selectedRelativeContinuation_geometricMaslov_of_originalPacketWeight`;
- `selectedRelativeContinuation_area_eq_originalDegree_of_originalPacketWeight` and `selectedRelativeContinuation_actualCollaredArea_eq_originalDegree`.

They keep the original packet weight and original native strip, both selected base parameters, the two independent relative parameters, every nonnegative neck including zero, and complete paths. The endpoint charts are chosen before the relevant families and strips; cap witnesses, canonical chains, common charts and exhausting cuts are carried through the downstream statements. No target cap, class, index, area or energy conclusion has been added as an assumed adapter.

Removing these five `conditionalOn` entries records that their one inherited representation condition has now been met. It does not treat an unrelated missing theorem as proved.

## Existing compiler and mathematical evidence

| Contribution | Accepted source / checked integration | Original strict proof evidence |
| --- | --- | --- |
| Relative family and confinement | `32eb0c811b2ddaf3abd924318d4231ed5cc285e0` | Successful run 47782169343; 21 fresh roots, 20 implementation origins, 538 actual-origin declarations, 175 private declarations, 260 required public heads. |
| Analytic correction | `54ce3384e31724ea978b53ad27bb91598b5cc5a6` | Successful run 47806765541; 7 fresh roots, 6 implementation origins, 79 declarations, 41 private declarations, 33 required public heads. |
| Full-product collar | compiled source union `9ef05c01a9d3dcfee0b09093d1a284352b430094`; proof `6f91520121519abbf385ad5e33dcdc21fa4187da` | Successful run 47818700065; 10 fresh roots, 9 implementation origins, 145 declarations, 9 private declarations, 84 required public heads. |
| Endpoint caps and endpoint area | `ef9e339665dee67d3ce70daf437f0691c383873d` | Accepted fresh native strict root records: 13 roots, 11 implementation and 2 audit roots, 384 actual-origin declarations, 78 required public heads. |
| Collared class | `b14a17d1d2d8d0c93267080b0a2d1d783ad6c969` | Accepted original fresh native strict records: 17 roots, 16 implementation origins, 469 declarations, 253 private declarations, 127 required public heads. Later hosted run 48140773657 succeeded for the same source; this review does not reinterpret that observation as an independent extraction. |
| Collared Maslov | checked integration `ccb68737e5353710076694ebb8aa0384bd033a15`, PR head `a549e8f2c32284b764b2d215a8ae4e3f42ffc31a` | Successful run 48182063384; 8 fresh roots, 7 implementation/consumer origins, 183 declarations, 143 private declarations, 18 required public heads. |
| Collared area-degree | proof `546cf75ca927b0c27d60fe3c242868a3a239ae81`, checked integration `17059c6107815b94f07f2fe416981621a06916f1` | Successful run 48212025725 and independent original-artifact review 48217551343; 9 fresh roots, 345 declarations, 277 private declarations, 28 required public heads. |

The exhaustive recursive audits admit only `propext`, `Classical.choice` and `Quot.sound`. Mathematical acceptance is recorded separately from artifact consistency. In particular the area-degree machine report's acceptance flag remains “none”; its `final-review.md` supplies the original mathematical Conditional acceptance.

Authoritative original review paths, relative to `blueprint/evidence`, are:

- `native-relative-continuation-curvature/parent-source-review.md` and `parent-reviewed-sources.json`;
- `native-relative-continuation-curvature/referee-review.md` and `reviewed-sources.json`;
- `continuation-boundary-collar/acceptance.json` and its contract/source reviews;
- `actual-continuation-endpoint-caps-19401/verification.json`;
- `collared-class-c70e/verification.json`;
- `collared-maslov-7ecd/verification.json`;
- `collared-area-degree-63e3/final-review.md` and `independent-review.json`.

## Current source identity and limits

The accompanying `continuation-source-identity.json` records 85 distinct owned source/audit paths across the seven contributions. Every accepted Git blob equals the corresponding blob at the pinned current main. For the first 38 family, correction and collar paths, both versions were also fetched and their complete source text compared directly. Historical SHA-256 values are preserved as historical manifest fields rather than represented as new hashes computed in this review.

All three package/compiler configuration blobs (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`) match the seven accepted source snapshots. All 1107 project source blobs in the accepted collar consumed-source manifest match current main. All 2909 project source blobs in the accepted Maslov source closure also match current main.

A broader comparison of preexisting project sources discloses a later proof-tactic repair in `Floer/UnaryStripExpandedEvaluation.lean` relative to the original family, correction and endpoint snapshots. Its old/current statements and definitions are unchanged. The collar snapshot has two further unrelated ordinary-family source changes; none is in its 1107-source consumed closure. The later class, Maslov and area-degree snapshots have three unrelated disc-source changes; none is in the reviewed 2909-source closure. The machine report lists these differences explicitly.

There was no new compiler run in this review and no assertion of a whole-project clean build. Existing successful strict proof evidence, current exact source identity, and this separate original-contract review are the grounds for the scoped status changes. If the integration changes a guarded source or package configuration, repeat the corresponding source and evidence review before accepting that changed integration.

## Remaining mathematical work and net reduction

The corrected interval has one finite boundary face and the original ordered broken end. That removes an unnecessary construction requirement and lets four already formalized exact-family results satisfy their active actions. The five descendant conditions then disappear by their exact preserved producer relationships.

All existing Open state/joint-section, global regularity, Fredholm-index, final continuation-energy, small-energy, equation-passage, compactification, gluing and count actions remain. No such task is hidden inside a new “family adapter” or replaced by an assumed conclusion. This review adds no nodes, changes no needs and preserves the original selected witnesses.
