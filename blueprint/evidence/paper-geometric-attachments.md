# Paper-level geometric attachments

This contribution constructs three families of objects on the paper's original graph data: the noncompact cylindrical boundary branes, physical preglues for every ordinary stage, and native physical tubes around the remaining graph-product disc branches. It uses existing local Floer results and standard geometric constructions to discharge the graph-specific attachment steps.

**All 22 new Lean sources passed strict local verification with warnings treated as errors.** The contribution closes four exact actions: actual cylindrical brane attachment, the complete finite cylindrical chord carriers, literal physical pregluing at every ordinary stage, and native physical tubes for the remaining original graph-product disc fibres. The broader graph analytic endpoint remains open. The [integration receipt](paper-geometric-attachments.json) binds the exact sources, successful strict commands, preserved logs, artifact snapshots and independent mathematical reviews. Publication is on `codex/paper-geometric-attachments`, [PR #2](https://github.com/gexahedron/unit-vector-flows-lean/pull/2).

## Actual cylindrical branes and complete chord carriers

The new `CylindricalGraphBraneAttachment*` modules construct the actual maps, rather than assuming an analytic presentation of their support sets. The lower compact embedding is the original vertex parametrization followed by the original Hamiltonian time-one flow and selected-edge coordinate map. Its noncompact extension is the actual graph over the real cylinder coordinate. The upper embedding is the completed trace times the unchanged remaining stage. The remaining factors include the empty-index case.

The support equalities refer to the original `actualSharedData`, `chordFinalLower`, and fixed-boundary upper label. Smoothness, Lagrangianity, properness, compact-factor closed ranges, and determinant tangent presentations are attached to these same maps. The construction does not use a compactness predicate for the noncompact branes.

`outgoingChords_finite` and `incomingChords_finite` transfer the existing full-carrier equivalences onto these constructed branes. `exists_selectedHeight_constructedBranes_finite` invokes the original height selector once and keeps its same height, original endpoint nondegeneracy and original finite end carriers throughout. It covers the whole incoming and outgoing chord carriers, not just a finite collection of selected paths.

This closes `cylindrical-test-curves--actual-brane-attachment` and `cylindrical-test-curves--whole-cylindrical-chords-finite` at their exact recorded scopes. Regularity of all strips, confinement, the physical energy/index calibrations, and continuation to independently chosen ordinary-stage data remain their own obligations. The cylindrical height is not identified with a separately selected ordinary-stage family.

## Pregluing on the same ordinary family, including its base

The new `OrdinaryStagePreglue*` modules accept the original `OrdinaryStageFamily P`. For a nonempty stage and an original middle chord they construct one normalized simultaneous chart from that same family's generic axes and Hamiltonian. This choice precedes the two strips and the neck length. The resulting physical map is the original chord-flow preglue, with the original nonlinear boundary traces and both complete exterior chord paths. Its tails are literally translated original strips and its original Floer residual vanishes off the neck.

The empty stage is essential to the action's stated scope. It is handled by restricting each original graph strip to its vertex factors, pregluing those local strips in charts fixed from the original middle chord, and reassembling them through the original incidence coordinates. `BasePregluePacket` retains the actual factor maps and their equalities to the prescribed preglue formula. `eventually_allStagePhysicalPreglue` therefore covers every stage, including the empty stage and the vacuous disjoint-final case. A separate theorem supplies one threshold for an explicitly finite family of matching pairs; it does not infer finiteness of strip moduli from finiteness of chords.

The literal construction needs neither strip regularity, `SelectedEndJets`, nor `StageWeight`. The theorem has these weaker logical inputs even though this status/evidence update preserves the guarded blueprint's existing structure and conservative end-jet arrow. The stronger weighted error estimate does use the original `StageWeight` and round ends, yielding a decay rate larger than the retained weight with constants chosen before the neck length. Its physical residual has not been identified with the separately restored completed section. That attachment, the nonlinear correction, actual native recovery, and coherent collars remain open.

## Native tubes for every original graph-disc fibre

The `Graph*Disc*` modules first construct a finite-product equivalence on the actual native completed source. It controls the original value and both Cartesian derivative slots and proves the corresponding boundary-preserving split and join. It then builds finite-product tubes with a positive common radius and a dense represented smooth core.

Constant trine and antidiagonal factors use the genuine Morrey value reader and a totally-real adapted chart. Their boundary plane is the range of the derivative of the original embedding. Combining these constant factors with the existing active trine and hemisphere tubes gives whole vertex-product and mixed-stage tubes. The ambient regrouping derivative is proved to be the same explicit coordinate isometry used on the completed source.

`exists_graphVertexNativeFibreTube` and `exists_graphStageNativeFibreTube` quantify over the entire original native Maslov-two evaluation fibre. They return a representative with the original full class, the exact original quotient point, normalized mark, and the constructed tube centered at that representative. The same chosen neighborhood, core and map retain off-shell membership in the original graph brane and smoothness on the core. This is the representative-existence form required by the native disc endpoint interface.

These constructions close `round-minimal-disc-charts--remaining-physical-tubes`. The broader graph endpoint action remains open: the same-chart physical Cauchy--Riemann section, moving tangent-frame identifications, full and sliced Fredholm/index/surjectivity statements, automorphism slice, nonlinear quotient chart, and evaluation derivative still need their attachments. A completed source and a physical tube do not supply those additional analytic properties.

## Paper correspondence

The relevant cylindrical graph and trace formulas and the ordinary-stage product geometry agree with R45. No manuscript edit is indicated by these constructions.

The strip-end naming deserves an explicit dictionary. In the paper, a strip `x -> y` has `x` at negative infinity and `y` at positive infinity. The same physical strip is named `Strip A y x` in Lean. Therefore the paper's increasing-coordinate matrix is the transpose of the native cochain reader. Existing theorems in `NativeCylindricalDiagonalCounts` and `TrineHeightFiniteDifferentialConvention` prove this correspondence using the identical strips and weights. No coordinate reflection, class negation or weight inversion is involved. The signed boundary formulas, forbidden cylindrical block and final graph argument are consistent with that dictionary. The independent convention review records the exact source identities and the limits of this comparison.

## Verification and exact boundaries

The new sources were checked with Lean 4.36.0 on the repository's pinned dependency configuration. Every successful command used `-DwarningAsError=true`; the only nonempty implementation logs contain informational profiling. All four audits enumerate the actual originating declarations, including private and generated declarations, check required public heads in their defining owners, and recursively restrict axioms to `propext`, `Classical.choice`, and `Quot.sound`.

| Package | Implementation origins | Originating declarations | Private declarations | Required public heads |
| --- | ---: | ---: | ---: | ---: |
| Actual cylindrical branes | 4 | 163 | 60 | 52 |
| All-stage physical pregluing | 4 | 208 | 85 | 28 |
| Whole graph-product tubes | 10 | 321 | 245 | 72 |
| **Disjoint total** | **18** | **692** | **390** | **152** |

A second focused graph audit checks 131 declarations and 38 required public heads in three of those ten graph origins. It is a subset and is not added to the total. The package has 18 implementation files and four audit files.

Independent source reviews check the precise original objects and consumer contracts, not only the syntax of the new theorems. The final graph review is split: its main referee reviewed nine implementation owners and both audits; a separate referee reviewed the mixed-stage wrapper after the first referee repaired its compiler-facing coercions. All final source hashes match the successful builds.

The receipts distinguish what was recorded before a compiler invocation from post-replay snapshots. The selected preglue and graph worker receipts bind their recorded direct dependency artifacts. The mixed-stage tube records all 55 direct-import companion hashes before and after the successful check, unchanged. Cylindrical dependency hashes and the root's supplemental four-module graph dependency hashes are post-replay snapshots; they are not described as historical precompile hashes. Imported foundations retain their separate verification boundaries. This contribution does not claim a fresh strict replay of the entire project or every transitive dependency.

The two dependency batches needed for these targets completed successfully. Failed development attempts and one deliberately interrupted slow Clifford attempt are not counted as successful checks. Exact accepted commands, logs and final artifact fingerprints are preserved in the evidence directory; no build cache or binary artifact is committed.

## What these reductions leave to prove

The new constructors remove assumptions that the paper's particular graph geometry has already been attached to the local analytic theory. The cylinder consumer now receives actual smooth proper Lagrangian presentations and full finite chord carriers. Pregluing receives the literal map on the original family, including its base stage. The graph-disc consumer receives the actual completed source and physical tube at the correct native fibre point.

The following conclusions are deliberately not inferred from those constructions:

- A finite chord set does not establish finiteness of isolated strips.
- An exponentially small physical preglue residual does not identify that residual with the restored completed section or produce a corrected native strip.
- A physical disc tube does not supply its nonlinear section, moving physical tangent frame, full or sliced Fredholm operator, quotient chart, or evaluation differential.
- A selected cylindrical height is not automatically the data selected for the ordinary-stage family; the independent-data continuation obligation remains.
- These constructors do not prove the geometric differential-square identity, coherent compactification collars, or the final common finite-count witness.

The conservative end-jet arrow into the preglue action is preserved with the frozen graph, although the literal new constructor has weaker logical inputs. Supporting weighted error results retain the same positive original weight. No witness is silently reselected across these uses.

## Integration boundary

The initial source checkpoint started from main `a79da3bb169080df9a62d53e8425f40ef4101113`. Integration subsequently incorporated main through `5f2d89d66db0b235b9a192eb42fb7e266b152f6c`, including the concurrent selected-translation, punctured-level and same-fibre-symbol additions. All 22 sources remain additive relative to that main. Quadradot's round-product, mixed-stage and fixed-boundary implementations, the ordinary-family and selected-data implementations, the cross-block lane, and the smooth-gluing lane are consumed unchanged. No existing Lean source, pinned dependency configuration, root umbrella or R45 manuscript is modified. The blueprint reuses the upstream frozen structure and positions: 558 actions and 1,180 arrows, with exactly four status promotions, giving 416 Formalized, 138 Open and 4 Conditional. These counts do not measure the mathematical fraction of the proof completed.

The unconditional graph theorem is still open. These are geometric constructions that remove specific missing premises; they do not supply the final common finite-count witness or the geometric differential-square identity.
