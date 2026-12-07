# Manuscript correspondence: retained relative-continuation readouts

## Identity and scope

- Repository: `gexahedron/unit-vector-flows-lean`.
- Reviewed proof commit: `e32d736400572813916f868c33f96934c3c654a7`.
- Manuscript: `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`.
- Manuscript SHA-256: `f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e`.

This map was re-authored on 2026-12-07 from the same-session manuscript/source correspondence review after the earlier executor files became unavailable. It is a new document and does not claim byte identity with the earlier local map. It records correspondence and scope, not strict-compilation, axiom-audit or authenticated-artifact acceptance.

The main new theorem is `JainFirst.Pairwise.NativeRelativeContinuationSection.exists_compactRelative_nativeContinuationSection`, in `JainFirst/Pairwise/NativeRelativeContinuationSectionCompactAttachment.lean`. At an actual native solution of the retained compact relative family, it constructs a physical weighted chart and a jointly smooth section in the original state, the real neck parameter, and the full Hilbert perturbation parameter. Physical interpretation holds on the finite neck neighborhood of the selected center. The theorem does not prove the entire continuation-homotopy argument or Proposition `prop:cone`. The broad `continuation-analysis--parameter-sections` action remains Open.

## Exact source identities

| Module under `JainFirst/Pairwise/` | Reviewed SHA-256 |
|---|---|
| `NativeRelativeContinuationSectionCompactReadout.lean` | `ce97ac475f3778e750e657421ac54a3afa0a863ffa35b69ff8bbf9668f7eb619` |
| `NativeRelativeContinuationSectionNativeZero.lean` | `5267a13ed2db8df93e00ad40e578b509c87844b4f397f07d394eec2544d208bb` |
| `NativeRelativeContinuationSectionCompactAttachment.lean` | `22a71ce267e226263a57b8c8a189929e29bdd049e2694add7d60da284f37080b` |
| `NativeRelativeContinuationSectionMovingReadout.lean` | `2fc05c6fe3eab019a624eff94d7ce9c770a9ed345079196a06cfc459292c9fa0` |

## Exact manuscript anchors

| Manuscript location | Correspondence of the formal source | Limit of the correspondence |
|---|---|---|
| Section 3, **Weighted Floer cohomology of pairs**, `sec:intersection`; **Fixed boundary structures**, equation `eq:fixed-boundary-structures`; Hamiltonian convention immediately afterward | The section represents the literal residual `u_s + J_{s,t}(u_t - X_H)`. The constructed tube retains both embedded branes, both entire parametrized chord paths, and the actual tangent planes. It uses `selectedCompactRelativeData Qf Qr bf br T c`, whose almost-complex structure may vary with the geometric parameter. | Boundary embeddings and the selected comparison members are supplied. The construction does not derive regular selection or impose unstated Lagrangian or nondegeneracy properties on arbitrary embeddings. |
| Section 3.1, **The two-ended strip argument**, `subsec:cobordism`, proof of Proposition `prop:cone`; **Uniform curvature along the relative homotopies**, especially the compact fixed-boundary comparisons | The paper retains two already selected comparison members and constructs a neck-dependent round trip with relative perturbations disappearing at the identity and separated limits. The compact section applies to the previously constructed `selectedCompactRelativeData`, retaining the supplied `Qf`, `Qr`, `bf`, and `br`, including parameter dependence of `J`. | Construction of the actual relative datum is upstream in `NativeRelativeContinuationCompactRelative.lean`. The new attachment supplies its local analytic section; it does not establish energy bounds, regularity, compactification or the broken-boundary identity. |
| Section 3.1, proof of `prop:cone`, the planar change of variables `Phi_{-(1-t) rho(s)}` following equation `eq:planar-collar-area` | `relativePhysicalReadout_eq_tube` identifies the finite moving readout with the actual `relativeMovingTube` throughout the retained displacement ball. `domain_relativePhysicalReadout_eq` preserves the whole original coefficient domain for every shear parameter. `relativePhysicalReadout_reference` is literal identity at the reference parameter. | This is the readout/domain attachment. It assumes the actual reference cylindrical readout and does not yet construct full moving `G/F` coefficients or a completed moving section. The formal motion is reconstruction relative to the reference, rather than a claim of identical direction to the displayed straightening map. |
| Section 3, **Fixed-index energy bounds**, the invocation of `RS01` for nondegenerate ends; Section 5.3, `sec:antipodal-vertex`, proof of Lemma `lem:vertex`, **The counting data**, the common-weight and compact-window paragraphs | These explain the analytic background for the retained weight and end control. The compact local construction chooses `R = abs(T0) + 2` before the tube radius, obtains exact common tails, and constructs the coefficient domain and section using that same radius. | The vertex passage is an example of the weighted-chart method, not a theorem establishing the relative-continuation case. `ContinuationStripFullEndJets u delta` remains an explicit input. The new result does not derive all relative-family end jets or select a new weight. |

## Assumptions replaced by constructions

The accepted `compact_section_realizes` interface required supplied smooth coefficients `G` and `F`, their identities with the native expression, a bounded background and its open domain, all belonging to the supplied tube. The accepted `compact_coefficients_of_retained_readout` reduced these obligations to a smooth physical readout, source clock, first-jet background, ambient retraction and injective coefficient domain belonging to that same tube.

`exists_fixedSphereProductReadout`, in `NativeRelativeContinuationSectionCompactReadout.lean`, now constructs those witnesses together from the actual solution for any prescribed nonnegative source cutoff. It constructs the tube and boundary frames, finite feature map and its entire first jet, smooth readout and clock, ambient retraction, bounded background, and common open coefficient domain. There is no subsequent identification with an unrelated independently chosen chart.

`exists_compactRelative_nativeContinuationSection` passes that single record directly into the accepted coefficient calculus and section realization. Its conclusions include joint smoothness, literal zero at the original solution, actual state and full parameter derivatives, exact physical residual readback on the smooth core, smooth-core zero equivalence, and the uncut weak coordinate equation for arbitrary completed zeros. The original radius and weight remain the same throughout.

## Natural analytic inputs retained

The theorem still receives the two compact continuation families, their selected parameters, the two smooth boundary embeddings, the center parameter, and an actual `ContinuationStrip` for that datum. The definition in `JainFirst/Floer/ContinuationCore.lean` already includes the full continuous endpoint maps, both boundary conditions, closed-strip smoothness, the native equation, and finite energy. The new construction does not prove existence of such a solution.

The weight satisfies `0 <= delta`, and `ContinuationStripFullEndJets u delta` is explicit. In `JainFirst/Unconditional/ContinuationEndJets/Interfaces.lean` this requires positive rates strictly above the same `delta` at both ends; all-order exponential estimates toward the actual full parametrized chords in every smooth finite-dimensional ambient readout and native `extChartAt` readout; and global closed-strip jet bounds, including the first derivative. This is stronger than pointwise convergence to chord endpoints. The construction uses the global first-jet component through `global_firstJet_bound_of_continuationStripFullEndJets` in `ConsumerFit.lean`; it does not separately derive that input.

The repository already supplies natural end-analysis machinery: `ordinaryContinuationEndJets`, `ordinaryToCylindricalContinuationEndJets`, the generic exact-collar tail engines in `ContinuationEndJets/CompactContinuation.lean`, and the common-weight construction. Applying these to each required relative member must preserve the exact end operators, collars, chords and original weight. The paper cites `RS01`, Robbin-Salamon, *Asymptotic behaviour of holomorphic strips*, for end-decay background. That citation is not substituted for a Lean proof.

Completed zero recognition here gives the uncut weak coordinate equation. Recovering a smooth finite-energy native solution and proving native-to-weighted coverage for the same relative family require attachment of the existing native zero-chart machinery.

The new theorem does not assert Fredholmness or surjectivity. The accepted `compact_geometricDerivative_isFredholm` and `compact_geometricDerivative_index` reduce the real-neck extension to Fredholmness of the identical actual state operator. Once that input is attached, the extended index is the state index plus one. This matches the paper's one-real-parameter dimension discussion following `eq:continuation-energy`; it is not an index formula for the full infinite-dimensional Hilbert parameter.

## Strongest next attachment in this lane

Construct the actual moving finite coefficients and feed them into `moving_section_realizes` and `moving_section_jointAtCenter` in `NativeRelativeContinuationSectionMoving.lean`. The currently supplied `hG`, `hF`, `hGnative`, and `hFnative` must become conclusions for the same `relativeMovingTube`, completed state space, radius, feature jet and original `translatedData`.

The present readout proves the required geometric starting facts: joint smoothness, exact physical readback, vertical injectivity, and preservation of the original domain. The next calculation must differentiate the source variables with the parameter fixed, while retaining the parameter derivative of the shear in the total derivative. It must include the resulting horizontal and affine terms. This is a finite-dimensional coefficient construction followed by the accepted weighted-section machinery; it does not require re-proving general Floer compactness or altering the manuscript.

This proposal remains within the retained-readout/parameter-section attachment lane. It does not claim relative datum construction, common-weight or end-gap selection, regular-member selection, same-state Fredholm/index attachment, native zero-chart coverage, energy or cap bounds, gluing, or count identities. Those retain their existing owners and contracts.

## Revisions and manuscript conclusion

No mathematical manuscript correction was identified by the scoped review. The paper's global continuation conclusions still require the outstanding analytic and global attachments.

The NativeZero wording clarification was completed at `c9b8fdb0a48e5c48e7501fd3ae01e8916fbed664`: its completed-zero documentation states that the affine term is uncut in the same fixed tube and the parameter dependence belongs to the original continuation datum. It does not claim attachment of a parameter-moving tube, and no mathematical theorem was changed.

The current proof revision subsequently changes only a deprecated membership-lemma name and import visibility in MovingReadout, and two namespace qualifications of `SpatialStripTube.coordinateWeakDerivative` in CompactAttachment. The corresponding exact source hashes are recorded above. These repairs change no mathematical contract, construction, manuscript anchor, retained analytic input or scope limit. The manuscript bytes are unchanged. Strict compilation, exhaustive axiom audit and artifact acceptance for the exact current proof commit must be established separately.
