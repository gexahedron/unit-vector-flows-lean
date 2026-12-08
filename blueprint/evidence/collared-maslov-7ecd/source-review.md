# Independent original-contract and manuscript source review

Action: `cylindrical-continuation-energy--collared-maslov`.

Review date: 8 December 2026. Reviewer: the independent `phase_design` agent of session `7ecd`. The reviewer authored only the separate expanded `Consumer.lean` and this review record, and did not author the six implementation modules under review.

## Verdict

**Mathematical source review passes for the original geometric action, Conditional on the original selected-family prerequisite inherited from PR #117.** This is a source review only. At the time of this record the new files have not been accepted by fresh strict compilation, exhaustive origin/axiom audit or independent artifact/evidence verification. No blueprint promotion or compiler acceptance follows from this record alone.

The reviewed scope is the geometric Maslov of the literal **closed difference** of the original collared and capped full-product classes. It is not an absolute integer attached to an individual open strip, an analytic Fredholm-index theorem, an area/degree formula, or a construction of the independently owned selected relative family.

## Original contract and manuscript

The original action states: “Identify the geometric Maslov index of that same actual collared and capped relative class.” Its two inputs are the actual class-identification action and the intrinsic complete-trace Maslov-character action. The original source audit explicitly says that winding on the trace pair alone does not establish application to the same actual full-product class; the continuation datum, moving tracks, endpoint maps, class and parameter must be retained.

In `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, §3.1, the paragraph after `eq:planar-collar-area` uses the full fixed lower brane and upper trace brane and the identity

`ind D_u - ind D_v = mu([collared u] - [collared v])`.

Consequently the geometric object required by this action is the closed labelled difference of the same two collared strips with their complete matching ordered ends. The separate analytic-index action owns the equality to the Fredholm-index difference. The area-degree and energy actions own the subsequent numerical calculations. The current source fits this division without a manuscript amendment.

## Actual geometry and absence of an arbitrary-character premise

`NativeSections.lean` constructs `originalCollaredNativeSections` through `CylindricalGraphBraneAttachment.exists_nativeSections`. The lower range is the original height-flow image of the vertex carrier in the fixed outgoing planar profile. The upper range is the complete cylindrical trace times the untouched stage carrier. The support equalities are proved from the original native embeddings; neither a different lower brane nor a projected trace-only class replaces either label.

`originalCollaredNativeSections_lower` and `_upper` identify the two planes with the exact analytic embedded tangent images. `MixedStageCobordismRelativeSections.maslov` is the established closed labelled tangent-determinant winding on `ker PolygonClass.boundary`, not an integer character chosen to make an area formula true.

`discMaslov_eq_of_plane_eq` compares actual determinant sections by a fibrewise homotopy in their common positive determinant rays. `maslov_eq_of_plane_eq` then uses the simply connected full ambient product and its two labelled relative summands. This is independence of the extension away from the boundary, and does not erase a spherical factor or merge the two labels.

The independent `Consumer.originalMaslov_eq_of_native_tangent_readbacks` strengthens the check: it obtains equality of the full characters from each candidate's actual lower and upper embedded tangent readbacks. It does not take equality of characters or equality of all boundary planes as an external premise; surjectivity of the two literal embedding presentations supplies the pointwise plane comparison.

## Actual classes, complete ends and signs

`ClosedDifference.lean` proves equality of the entire compactified output and input collar paths from the original full paths and the two endpoint clock equalities. The interior data and clocks may differ. `actualCollaredClosedDifference` is formed by `closedSignedSquareDifference` on the two original collars, so closedness is derived from these complete path equalities.

The explicit transverse endpoint corrections are not individually discarded. `actualSewnWholeClass_sub_eq_closedDifference` uses the established correction cancellation for matching whole end paths. The sign convention remains the original first class minus second class; inside a single collar comparison it is the positive-end correction minus the negative-end correction.

`GeometricMaslov.lean` and `exists_actualCollaredDiscMaslovSum` retain the actual full ambient product and both ordinary relative labels. Their summands are integral relative classes, not assumed holomorphic discs. The geometric Maslov equals the sum of their determinant windings in that same class decomposition.

The expanded `Consumer.originalCollared_geometric_contract` exposes, in one consumer statement, the complete end-path equalities, a constructed closed class, its literal original-class readback, its sewn-class readback, and its two-label geometric Maslov sum.

## Caps and original selected families

`CappedMaslov.lean` starts with supplied actual cap records and retained centered charts. The threshold is chosen after these records, and the two late cut indices vary independently. Its one-way and relative theorems identify the actual capped difference with the original closed collared difference before evaluating the genuine native character. Neither a class identity nor an arbitrary character equality is assumed.

`SelectedApplication.lean` constructs the original endpoint chart pair before the auxiliary parameters and actual solutions. It fixes the native geometric character from the exact original fixed branes and applies the supplied-record theorem to the caps produced at the original packet weight. The two auxiliary parameters and both late cuts remain independent.

`SelectedRelativeApplication.lean` keeps `Kfirst`, `Ksecond`, `bfirst`, and `bsecond` fixed and uses the literal `translatedData` family. Its two necks are independent and nonnegative, so zero necks are included. Both relative parameter pairs, both solutions, and both late cuts are independent. Exact datum tails and exact compact-clock tails are proved from the existing producer; the original endpoint chart pair precedes all these choices. There is no replacement family or identification of independent interior parameters.

## Conditional prerequisite and remaining boundaries

The following prerequisite must be copied unchanged from the class-identification action:

> The original selected-data application of the fixed-boundary-collar action: the required retained continuation members and relative homotopy tracks are represented by the same one-way family and the literal translatedData Kfirst.family Ksecond.family bfirst bsecond T c family for every nonnegative T, retaining the original datum, packet weight, full chord paths, boundary labels and both selected base parameters.

The source does not prove that prerequisite. It also does not prove the actual linearization index attachment, numeric graph-degree calibration, area/energy identity, compactification, collars for moduli spaces, or the separately claimed root repair. No status credit for those actions is warranted.

No mathematical defect or manuscript mismatch was found in the reviewed source. Elaboration, strict-warning, public-export and recursive-axiom checks remain necessary and may require syntax or API repairs before acceptance.

## Reviewed bytes

Paths below are relative to `JainFirst/Unconditional/ContinuationCollaredMaslov/`. Changes to a theorem's statement, witness selection or proof argument require another source review. The consumer is separately authored review code and must itself be freshly compiled and included in the origin audit.

| File | SHA-256 |
| --- | --- |
| NativeSections.lean | `c0a18d615482271d20b55efac4432af1e31eb7ca83251079a8ae67c1f5db2e0a` |
| ClosedDifference.lean | `93a5c518c046cc908c43df41f10bcce4b80c5edcdf721c7ce528dc82579883f3` |
| GeometricMaslov.lean | `6a1c0e5cfa7fc0092e02e33c70dc1f6247ce7225761e78fb6ab7df77d8fcf8f8` |
| CappedMaslov.lean | `30f52293e16882222dde27b267d0bba12b761d50996f48117c71ef64de2780ff` |
| SelectedApplication.lean | `4a5d9be18e34432f610af6aab84857bfc31306a615443668302ab07b628fb1a0` |
| SelectedRelativeApplication.lean | `6246d82cb458d0d56d2a71fa6d85553131cde91cd576cdfec47ccaaedff4c9f0` |
| Consumer.lean | `5797cf3bcb7b089339c96df819eb62c5c8e00d8fd1ecd49cd22002ab93490fbe` |
