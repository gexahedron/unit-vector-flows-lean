# Independent original-contract and manuscript source review

Action: `cylindrical-continuation-energy--collared-maslov`.

Review date: 8 December 2026. Reviewer: the independent `phase_design` agent of session `7ecd`. Within the Lean contribution the reviewer authored only the separate expanded `Consumer.lean`, and did not author the six implementation modules under review. The scoped infrastructure review and the reviewer's exporter hardenings are recorded separately in `infrastructure-review.md`.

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

The following prerequisite hypothesis must be copied unchanged from the class-identification action:

> The original selected-data application of the fixed-boundary-collar action: the required retained continuation members and relative homotopy tracks are represented by the same one-way family and the literal translatedData Kfirst.family Ksecond.family bfirst bsecond T c family for every nonnegative T, retaining the original datum, packet weight, full chord paths, boundary labels and both selected base parameters.

For an eventual accepted Conditional entry, `conditionalOn.node` must be `cylindrical-continuation-energy--class-identification`. That is the immediate unfinished input carrying this exact inherited selected-family prerequisite. Its own `conditionalOn.node` is `cylindrical-continuation-energy--fixed-boundary-collar`, which is an ancestor rather than an immediate input of the collared-Maslov action. `blueprint/build.py` requires Conditional targets to be immediate `needs` entries. Referring to the immediate class-identification input preserves both the meaning of the hypothesis above and the frozen dependency structure; copying the ancestor's node identifier into this action would not.

The original title, statement and two `needs` entries remain unchanged. The hypothesis text above is preserved verbatim; only its carrier-node reference differs at this downstream action. This is a reviewed representation for a later acceptance update, not a status promotion in this record. Fresh compilation, exhaustive audit and independent artifact verification are still required first.

The source does not prove that prerequisite. It also does not prove the actual linearization index attachment, numeric graph-degree calibration, area/energy identity, compactification, collars for moduli spaces, or the separately claimed root repair. No status credit for those actions is warranted.

No mathematical defect or manuscript mismatch was found in the reviewed source. Elaboration, strict-warning, public-export and recursive-axiom checks remain necessary and may require syntax or API repairs before acceptance.

## Focused elaboration-repair review

After the initial hosted incremental failure, the reviewer checked the complete seven-file source diff against `fe6aaee8b57eed731598b9aee06018174c09e2b0`. The repair preserves all mathematical hypotheses, conclusions, original witnesses and independent parameters. No selected-family prerequisite was discharged, weakened or replaced.

The changes qualify the intended `JainFirst.Pairwise` namespaces, make the existing full ambient/model types explicit in later variable declarations, replace projection/show notation with the same support accessors and smoothness proof constants, and import the already established contractible/product instances and equator point used by the proof. The intrinsic comparison uses definitional readback of the same determinant-square section maps and their fibre coordinates in place of invalid rewrite syntax on local values. The native section choice, actual tangent carriers, signed collar difference, cap records, full ordered ends, clocks, necks and original packet weights are unchanged.

The next hosted incremental log, from run `48172520056`, exposed omission of the two endpoint-clock equality hypotheses from the inferred binders of `actualCollaredSquare_end_paths_eq`. The one-line repair `include hStart hFinish in` restores the hypotheses already declared in the section, used by the original proof and supplied by every downstream caller. The original reviewed contract requires these equalities at both ends; no equality of interior clocks or continuation data is introduced. The reviewer checked this exact diff and rebound the `ClosedDifference.lean` hash below. This is restoration of the intended hypothesis binders in a previously failing declaration, not acceptance of the invalid stronger statement that omitted them. The observed incremental success of `NativeSections` and `GeometricMaslov` in that run is not a fresh strict or exhaustive-audit verdict.

A focused follow-up review found the identical inference issue in `Consumer.originalCollared_geometric_contract`: its closed class is existentially quantified, so its declared endpoint-clock equalities occur only in the proof rather than in a named class expression in the result type. The same explicit `include hStart hFinish in` restores those intended binders. Both include directives are placed before their theorem documentation comments. The reviewer checked these exact two tiny changes and updated both source hashes below; the proofs, original endpoint equalities, existential class construction and independence of interior clocks/data are otherwise unchanged.

This is a source-only semantic-diff approval of the repaired bytes below. It does not convert the failed hosted run into a passing run and does not assert that these repairs now compile. Fresh strict compilation, exhaustive actual-origin axiom review and artifact verification remain pending.

The third scoped run, `48174137767`, compiled `ClosedDifference` and exposed a parser conflict in `CappedMaslov`: its local notation `M` also reserved the token in the named argument `(M := M)`. The independent reviewer checked the exact change of that local shorthand to `Target`, retaining `(M := Target)` and the identical full ambient type. No hypothesis, cap, class, character or witness changed. The reviewed file hash is recorded below; the repair itself has not yet received fresh compiler or audit acceptance.

The fourth scoped incremental run, `48177450542`, compiled `CappedMaslov` and exposed ambiguous short names in the two selected applications. The reviewer checked the exact qualification of `movingLowerTrack`, `movingBoundaryClock` and the endpoint clock lemma to `Pairwise.NativeCylindricalSelectedComparison`. These are the definitions in `NativeCylindricalSelectedComparisonGeometry.lean` used by the accepted PR #117 `SelectedClassApplication.lean` and `SelectedRelativeClassApplication.lean`, whose own namespace resolves these short names locally even though `Unconditional.ContinuationData` is also open. The full lower support, profile clock, original datum, native family, endpoint charts, selected base parameters and all independent comparison/relative choices are unchanged. Both refreshed selected-source hashes below bind only this name-resolution repair; the observed incremental success is still not a fresh strict or exhaustive-audit verdict.

The fifth scoped incremental run, `48178970534`, compiled `SelectedApplication` and found that `SelectedRelativeApplication` could not unfold the non-exposed definition `ContinuationData.AgreesOnSlice`. The reviewer checked the sole added line, `import all JainFirst.Pairwise.ContinuationChartCaps`, against the identical direct import in the accepted PR #117 `SelectedRelativeClassApplication`. That definition is exactly the existing conjunction of literal Hamiltonian and almost-complex-structure agreement on a slice. The repair supplies its definition to the two existing tail proofs; it changes no theorem, hypothesis, exact tail datum or witness, and the import-all is not publicly re-exported. The updated relative-source hash below records this source-only repair, with strict compiler and audit acceptance still pending.

The sixth scoped incremental run, `48180873607`, compiled `SelectedRelativeApplication` and left one consumer goal after the existing lower-embedding range rewrites: equality of the lower support with profile `cylindricalTestProfile W.H (W.C + 1)` and the same support with `W.outgoingProfile`. The added `rfl` closes exactly this definitional equality: `NativeCylindricalTestWindow.outgoingProfile` unfolds to `cylindricalTestOutgoingProfile W.C W.H`, which unfolds to that same test profile. No support, tangent readback, theorem statement, assumption or witness changed. The consumer hash below records this one-line proof completion; fresh strict compilation and exhaustive-audit acceptance remain pending.

## Reviewed bytes

Paths below are relative to `JainFirst/Unconditional/ContinuationCollaredMaslov/`. Changes to a theorem's statement, witness selection or proof argument require another source review. The consumer is separately authored review code and must itself be freshly compiled and included in the origin audit.

| File | SHA-256 |
| --- | --- |
| NativeSections.lean | `4897bf73467888d42635dfbd0f05984fb85dbac762cf2b67f539828bece4d373` |
| ClosedDifference.lean | `9ff965fd62efefff852ca751e8167485a72a8bf5af14b35db656e8cee0a261a3` |
| GeometricMaslov.lean | `2d9ae4c1a8f1edb5f9803e5297c6898469d45ab23d4ba31f3565ff425c38c127` |
| CappedMaslov.lean | `a2fd0175c1582f4f06c7ea10331e7fdf02f4464a769936328d4f360cc9697c55` |
| SelectedApplication.lean | `f29636f65c2699f358d6808264814b16f437371058947a89a31cbb20c0a295a6` |
| SelectedRelativeApplication.lean | `ada6004e16bec49e85868f25aacccbebee2ad702bcc9a6b542737d1a37685008` |
| Consumer.lean | `1c626fb2ac53b8e5bf23c92efef0d63d29f4623c7b45f1e78f853dfab653f64f` |
