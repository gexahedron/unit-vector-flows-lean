# Native chain indices, full isolated fibres and low-index applications

This contribution to [PR #10](https://github.com/gexahedron/unit-vector-flows-lean/pull/10) closes the actual cross-ended retained Fredholm/Maslov attachment and proves finiteness of every complete original isolated fibre at every stage of the same ordinary family. It also proves the precise native index-two concentration alternative and the actual retained index of the existing pairwise Newton correction.

The original family `P`, retained `StageWeight`, full Hamiltonian chords, actual `selectedSection` derivatives, and selected profiles/subsequences/centres are kept throughout. The result is a reduction to already proved analytic and topological theorems with their genuine native inputs constructed. It is not a proof of the final graph theorem: complete low-dimensional compactifications, the required all-stage correction family and coherent collars remain separate.

## 1. The actual cross-ended index identity

For a proper stage and an arbitrary finite matched chain of original strips, write

\[
q=[u]-\sum_{i=0}^{N}[v_i].
\]

Full exterior and adjacent chord matching make this literal labelled class closed. The new theorem proves

\[
\operatorname{ind}D_u-\sum_{i=0}^{N}\operatorname{ind}D_{v_i}=\mu(q),
\]

where each operator is the original retained section linearization at the unchanged positive weight. A second exported theorem states the same identity using the actual `fderiv` of each retained `selectedSection.chart.sectionMap` at zero. Stationary components are allowed. No regularity assumption is needed for this identity.

The proof constructs the missing endpoint normalization. It chooses normalized transverse models and spectral angle factors once for each full chord, before varying its occurrences as component inputs or outputs. The existing absolute weighted Euclidean index theorem then computes the index of every original retained operator. Its correction terms depend on the chord. A constructed axial unitary gauge makes the physical readouts coherent on common chords, including an input paired with the next output, and preserves each lower-minus-upper boundary angle. The corrections telescope along the literal original chain.

The geometric side constructs extending frames in the actual native tangent bundle, retaining the forward Hamiltonian differential. Certified constant-end transports promote the physical midpoint comparison to agreement on every point of each full chord face. The squared determinant bundle and the original labelled determinant sections then give actual Thom-pair lifts. Their scalar extensions may vanish in the square interior, as required to represent nonzero winding; they are nonzero on the full boundary. Matching vertical lifts and coefficient paths telescope. Dense physical tangent-plane identities identify the horizontal phases with the analytic boundary frames. This proves

\[
2\pi\,\mu(q)=\operatorname{angle}(u)-\sum_i\operatorname{angle}(v_i).
\]

Combining the two calculations gives the actual index identity. No index is defined through energy, no Maslov/index equality is a premise, and no unspecified endpoint or index provider is accepted.

The already proved physical closed-class energy identity now yields the genuine cross-ended formula

\[
E(u)-\sum_iE(v_i)=\pi\left(\operatorname{ind}D_u-\sum_i\operatorname{ind}D_{v_i}\right).
\]

Sources: [retained Fredholm attachment](../../JainFirst/Pairwise/NativeSelectedStageChainFredholm.lean), [actual readout constructor](../../JainFirst/Pairwise/NativeSelectedStageChainFredholmConstruction.lean), [native geometric attachment](../../JainFirst/Pairwise/NativeSelectedStageChainMaslovGeometryNative.lean), and [generic literal closed-class evaluation](../../JainFirst/Pairwise/NativeSelectedStageChainMaslovGeometry.lean).

## 2. Original index-one compactness and all-stage fibre finiteness

The existing extraction selects actual filled profiles, full chords, concentration sets and ordered centres. Its sharp physical mass estimate is

\[
\sum_i\left(E(v_i)+\sum_{z\in Z_i}\operatorname{cost}(z)\right)\le E(u_0),
\]

with cost at least \(2\pi\) for a boundary concentration point and \(4\pi\) for an interior point. For an original index-one source, the new cross-ended formula gives

\[
E(u_0)-\sum_iE(v_i)=\pi\left(1-\sum_i\operatorname{ind}D_{v_i}\right).
\]

The same retained regular member has nonnegative component indices, including its stationary strips. Hence total concentration cost is at most \(\pi\), so every concentration set is empty. Essentiality of the actual profiles now makes all of them nonstationary. Their original nonzero translation directions give index at least one. There is therefore exactly one profile, and its original index and energy are exactly those of the source.

The topological attachment proves convergence in the actual native strip topology after the original selected translations, and in the original translation quotient without changing the quotient points. The supporting singleton theorem establishes convergence of its entire supplied selected sequence, using an every-subsequence contradiction with the same profile and centres. Actual finite-profile energy conservation identifies the limiting energy; energy continuity in an arbitrary map topology is not assumed. The retained index-one limit is isolated in the original quotient, so the selected quotient sequence is eventually exactly constant.

An injective sequence in the full original isolated carrier would therefore have an eventually constant subsequence, a contradiction. This proves proper-stage finiteness of the entire `IsolatedStrip input output` type, with no energy cutoff or finite subcarrier.

The empty stage uses a different, already proved route. The unchanged `OriginalLocalPacket` has whole native local-trine fibre finiteness. The exact `P.baseHamiltonian` and `P.baseComplexStructure` identities identify the same base datum with the vertex product. The actual native product quotient theorem transfers local finiteness to every complete original base fibre. This branch needs no new retained base operator or weighted conjugacy theorem.

The final theorem is

```lean
NativeSelectedStageCompactness.
  originalPacket_retainedRegular_allStage_isolated_finite
```

It concludes `Finite (IsolatedStrip input output)` for every stage and complete original chord pair, retaining the same `P`, `hw`, retained regularity and original local packet at the original weight. The packet itself is supplied by the already proved original selector; no new local or global finiteness hypothesis is introduced.

Sources: [all-stage endpoint](../../JainFirst/Pairwise/NativeSelectedStageCompactnessAllStages.lean), [proper-stage whole carrier](../../JainFirst/Pairwise/NativeSelectedStageCompactnessFiniteness.lean), [actual native convergence](../../JainFirst/Pairwise/NativeSelectedStageCompactnessConvergence.lean), [concentration exclusion](../../JainFirst/Pairwise/NativeSelectedStageCompactnessConcentration.lean), and [same-packet base attachment](../../JainFirst/Pairwise/NativeBaseStageRetainedFiniteness.lean).

## 3. The exact allowed index-two concentration shape

For an original proper-stage index-two sequence and the same selected profiles, any retained concentration costs at least \(2\pi\). The true index-defect energy formula and component nonnegative indices force the sum of profile indices to be zero. Original regularity makes every profile stationary with zero energy. Essentiality forces every retained level to contain concentration; the sharp budget then permits only one level and one boundary point.

The new sequence theorem proves all of the following for the same selected configuration: there is exactly one profile; its retained index is zero; it is the actual stationary Hamiltonian-chord map; the full exterior chords agree; all original source energies equal \(2\pi\); its concentration set is a singleton on the boundary; there is no interior concentration.

This excludes concentration-bearing multilevel configurations and every interior-concentration configuration. It does not construct an entire stable bubble tree or identify a geometric disc-face collar. Those are different remaining actions. Neither an exact bubble-class equality nor a no-neck mass equality is assumed.

Source: [native index-two concentration alternative](../../JainFirst/Pairwise/NativeSelectedStageChainFredholmConcentration.lean).

## 4. Index two for the actual retained pairwise correction

The earlier constructed native class-addition theorem says that every sufficiently long-neck regional zero of the original retained preglue has the sum of its two original component classes. Its literal closed source-minus-two-component class is therefore zero. The new cross-ended theorem gives actual retained index addition.

The final corollary applies directly to the existing `retainedCorrection` from the independent `Unconditional.StageGluing.Correction` lane, under the original `AllStripsRegular` premise required by that Newton construction. It uses that same correction function, its own region membership and zero proofs, and its original inverse, radius and threshold. Two matching index-one components yield a native corrected strip of retained index two for every sufficiently long neck. A zero or correction provider is not a new premise.

This is uniform for the fixed broken pair. It does not claim global neck smoothness, the full all-stage correction family or a collar.

Source: [actual retained correction index](../../JainFirst/Pairwise/NativeSelectedStageChainFredholmRecovered.lean).

## 5. Concrete progress on the retained empty-stage inverse

For any original retained base frame family `W`, the new sources construct exterior models, prove the shrinking-window and growing-neck C1 bounds, attach open round neighborhoods of full actual base chords, construct a genuine middle `NeckChart`, and construct its `PatchComparison` for that same `W` at the unchanged weight. The physical nonzero residual and both moving boundary planes are retained.

The actual uniform right inverse is still open. In particular, arbitrary realized base product charts do not yet supply the required derivative frame-change identification with the retained weighted operator. The precise selected-weight invertibility attachment for its constant neck model also remains separate. These geometric inputs are not presented as a completed inverse.

Sources: [actual middle comparison](../../JainFirst/Pairwise/NativeBaseStageRetainedComparison.lean), [exterior models](../../JainFirst/Pairwise/NativeBaseStageRetainedExterior.lean), [growing-neck bounds](../../JainFirst/Pairwise/NativeBaseStageRetainedNeck.lean), and [round neighborhoods](../../JainFirst/Pairwise/NativeBaseStageRetainedRound.lean).

## 6. Manuscript correspondence and blueprint scope

The reviewed manuscript anchors are §3, “Closed classes and relative indices,” the relative index/area formula, and “Fixed-index energy bounds,” including the ordinary finite strip count. The actual determinant normalization, source-minus-chain signs, spectral correction signs and factors of \(\pi\) and \(2\pi\) agree with those passages. No contradiction requiring a paper amendment was found, so the manuscript remains unchanged.

Five existing actions become Formalized:

| Action | Exact newly closed scope |
|---|---|
| `strip-compactness` | Whole original isolated fibres at every stage, including the base product |
| `strip-compactness--index-one-sequential-compactness` | Original nonstationary retained index-one sequences at proper stages |
| `strip-compactness--regular-quotient-isolation` | Actual regular retained index-one strips at proper stages |
| `ordinary-index-two-bubble-control` | The same selected native index-two concentration configuration |
| `local-index-gluing--proper-stage-recovered-index-two` | The actual existing retained pairwise Newton correction |

The two intermediate sequence/isolation statements are made explicitly proper-stage, matching the actual `selectedSection` contracts. The all-stage finiteness theorem handles the base independently. Existing node IDs, titles, groups, all frozen node positions and surviving arrow geometry are unchanged. Four incoming prerequisite sets are corrected to the actual proved route, with the exact removed/added arrows and source-based reasons recorded in the JSON receipt. The sequence proof uses ordered profiles, the genuine cross-ended index identity, original regularity and the represented quotient. Whole-fibre finiteness additionally uses original zero recovery and the exact base product theorem. Recovered index two uses the actual existing pairwise correction and the native class formula for its own regional zero. The stronger general energy/class conservation, smooth quotient coverage and complete all-stage correction constructions remain separate.

The full graph theorem, full low-dimensional stable compactifications, geometric boundary identifications, required all-stage correction family and coherent collars are not promoted. The retained cylindrical/continuation lanes and selected comparison endpoints remain independently owned.

## 7. Verification and concurrent work

| Check | Result |
|---|---:|
| New strict Lean roots | 33 |
| Exhaustive audits | 5 |
| Implementation origins | 28 |
| Actual-origin declarations | 410 |
| Private/generated declarations included | 229 |
| Required exported heads | 89: 72 theorems and 17 definitions |
| Final input/output/log hash comparisons | 1242 |
| Frozen graph | 568 nodes, 1236 arrows |
| Resulting statuses | 462 Formalized, 96 Open, 10 Conditional |

Each strict check uses the repository-pinned Lean 4.36 with warnings as errors. Its receipt binds identical before/after source, configuration and direct-import hashes and all five compiler output artifacts. Every final receipt and log is rehashed before publication. Inherited project artifacts are reused only when their exact source/configuration/direct-import/output receipts match; otherwise they are rebuilt. This is not a fresh whole-project compilation.

The audits inventory every declaration actually originating in each implementation module, including private and generated declarations, and check required exported heads and declaration kinds. Recursive axiom dependencies are confined to `propext`, `Classical.choice` and `Quot.sound`.

Independent disjoint-lane reviews cover the generic and native geometry, the actual Fredholm construction, singleton convergence, all-stage compactness, base retained inputs, index-two concentration and the original correction index. Exact reports and the complete receipts are collected in [native-chain-index.json](native-chain-index.json) and its companion directory. The final blueprint contracts receive a separate review.

Concurrent main changes through `36cbc9a0aa6e1dc6e92ecd1d4e7027d6b81b7ab3` are incorporated, including the cylindrical family ordinary-strip Fredholm contribution, exact normalized phase-zero coordinates, and the new cylindrical regular-end-data design with its nine additional actions. Existing Quadradot mixed-stage/fixed-boundary sources, Claude StageGluing/CylindricalFredholm sources, and Antigravity continuation sources are unchanged. All new Lean sources are additive. The actual `blueprint/index.html` is rebuilt using its current frozen layout.
