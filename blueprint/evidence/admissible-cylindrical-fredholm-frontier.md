# Fredholm frontier after the actual cylindrical family

**5 December 2026. Read-only source review; no new Fredholm theorem or blueprint promotion is asserted here.**

The supported family, complete end readbacks and common confinement window now supply the family-specific geometric hypotheses of an existing native ordinary-strip Fredholm theorem. The remaining ordinary-family specialization is an attachment to that theorem. The larger action also includes the manuscript's moving-boundary comparison and homotopy problems, whose native section and operator attachments remain separate.

## The exact action remains Open

The statement of `cylindrical-test-curves--all-strip-fredholm` is:

> Every actual strip required by the selected cylindrical count and continuation/homotopy argument has the needed native Fredholm realization.

Its unchanged inputs are `cylindrical-test-curves--actual-brane-attachment`, `cylindrical-test-curves--common-spectral-weight`, and `strip-fredholm`. The exact statement and dependency list are recorded in [milestones.json](../milestones.json). Proving ordinary strips for the supported family would be supporting evidence for this action; the continuation/homotopy clause must also be handled before the whole action can be promoted.

The manuscript explicitly uses moving lower graphs and the change of variables

\[
\Phi_{-(1-t)\rho(s)}
\]

to straighten their lower boundary while fixing the upper boundary. It then uses the full limiting end paths, the limiting boundary-plane identifications, and conjugation by the actual derivatives of these fibre maps. Those are part of the mathematical statement to be attached, as opposed to a consequence of planar confinement alone. See the comparison paragraph following `eq:planar-collar-area` in [the R45 manuscript, section 3.1](../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex).

## Existing native theorem for the ordinary supported family

The closest endpoint is

`JainFirst.Pairwise.exists_mixedStageCobordismRelativeFamilyUniformLabelSections`

in [MixedStageCobordismRelativeFamilyUniformSections.lean](../../JainFirst/Pairwise/MixedStageCobordismRelativeFamilyUniformSections.lean). It applies to the actual planar-times-sphere target and the actual lower and upper smooth Lagrangian embeddings. Its input is a family of native `StripData`, a finite enumeration of all its intersections, full tangent complements there, a closed set away from every complete end graph, and equality with one baseline complex structure outside that set.

The quantifier order is substantive: it chooses positive `r` and `η`, with `η ≤ r`, **before the family parameter and before the original strip**. For every parameter and every full native strip it then constructs a `MixedStageCobordismFamilyPhysicalSections` witness containing:

- An actual `CobordismFixedBoundaryAmbientFrame` for that same original map, its end readout jets, and a bound on the derivative of its frame matrix.
- An actual `CobordismFixedBoundaryCompactTube` for the two original embeddings.
- For every `0 ≤ δ < η`, an actual `CobordismFixedBoundarySpatialSectionData` on that tube, centred at the original map, whose section vanishes at zero and whose actual linearization is its derivative and is Fredholm.

The theorem constructs the physical frame; it does not leave a frame-existence or Fredholm certificate among the hypotheses. Its analytic input is the existing [CobordismFixedBoundaryFamilyUniformWeightFredholm.lean](../../JainFirst/Pairwise/CobordismFixedBoundaryFamilyUniformWeightFredholm.lean), specifically `exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm`.

The narrower baseline application is already present as `CylindricalGraphFredholm.outgoing_uniform_sections` and `CylindricalGraphFredholm.incoming_uniform_sections` in [CylindricalGraphFredholm.lean](../../JainFirst/Pairwise/CylindricalGraphFredholm.lean). Those theorems use the retained `actualSharedData`, cover the whole ordinary carriers, and include cross-incoming strips. Their analytic windows are also chosen before the strip.

## Suppliers now available for the same retained family

Fix the original graph, edge, reference structures, height `a`, stage `s`, chosen test window `W`, and one `ActualFamily F` around the literal `actualSharedData`. When the regular-visit theorem is needed, choose `bufferedWindow W` at the initial geometric selection and retain that one window everywhere thereafter. Neither the window nor the family is reselected after fixing curves, parameters, chords or strips. The buffered selector and its order of quantifiers are explicit in [NativeCylindricalAdmissibleVisits.lean](../../JainFirst/Pairwise/NativeCylindricalAdmissibleVisits.lean).

For one incoming or outgoing ordinary problem, use

\[
K=\overline{\operatorname{freeRegion}(\operatorname{RemainingDart}(e),W)}.
\]

The following are exact source suppliers. They retain the same original compact endpoint assumptions `hEnd` and `hFinite` used by the baseline ordinary construction.

| Premise of the existing family theorem | Available supplier and scope |
| --- | --- |
| The actual ambient form and compatible baseline | `form_isSymplectic` and `ActualFamily` in [NativeCylindricalAdmissibleFamily.lean](../../JainFirst/Pairwise/NativeCylindricalAdmissibleFamily.lean); compatibility also follows from the actual `StripData` fields through `stripData_freezeSmooth_compatible` in [HamiltonianImageContinuationData.lean](../../JainFirst/Pairwise/HamiltonianImageContinuationData.lean). |
| Exact lower/upper supports and genuine Lagrangian embeddings | `lowerEmbedding_range`, `lowerEmbedding_isLagrangian`, `upperEmbedding_range`, and `upperEmbedding_isLagrangian`, used explicitly by the baseline proofs in [CylindricalGraphFredholm.lean](../../JainFirst/Pairwise/CylindricalGraphFredholm.lean); their construction is in the [brane-attachment package](../../JainFirst/Pairwise/CylindricalGraphBraneAttachment.lean). |
| Zero Hamiltonian for every member, time and target point | `ActualFamily.hamiltonian_zero` in [NativeCylindricalAdmissibleReadback.lean](../../JainFirst/Pairwise/NativeCylindricalAdmissibleReadback.lean). |
| The same complete chord carrier for every member | `Family.chordEquiv` maps `HamiltonianChord (F.data b) L₀ L₁` to `HamiltonianChord base L₀ L₁`; `chordEquiv_val` is equality of the whole original continuous path. `Family.chords_finite` transports finiteness. All three are in [NativeCylindricalAdmissibleReadback.lean](../../JainFirst/Pairwise/NativeCylindricalAdmissibleReadback.lean). |
| Finiteness of the baseline whole carrier | `selectedHeight_outgoing_finite` and `selectedHeight_incoming_finite` in [NativeCylindricalGraphSelectedHeight.lean](../../JainFirst/Pairwise/NativeCylindricalGraphSelectedHeight.lean), from finiteness of the original compact end carriers. The incoming theorem retains `edge ∉ s`. |
| Complementary full lower/upper tangent spaces | `retained_outgoing_tangent_isCompl` and `retained_incoming_tangent_isCompl` in [CylindricalGraphFredholmTransversality.lean](../../JainFirst/Pairwise/CylindricalGraphFredholmTransversality.lean), from the retained original compact `NondegenerateChordEndpoints`. These use the actual trace atlas and include its polar points. |
| Closed `K` | `isClosed_closure`, with the actual `freeRegion` defined in [NativeCylindricalAdmissibleFreeRegion.lean](../../JainFirst/Pairwise/NativeCylindricalAdmissibleFreeRegion.lean). |
| Every entire end graph misses `K` | `ActualFamily.incoming_chord_protected` and `ActualFamily.outgoing_chord_protected` in [NativeCylindricalAdmissibleReadback.lean](../../JainFirst/Pairwise/NativeCylindricalAdmissibleReadback.lean). These apply to every point of each full chord path, rather than only its two endpoint values. |
| The entire native complex structure is frozen outside `K` | `Family.frozen` in [NativeCylindricalAdmissibleFamily.lean](../../JainFirst/Pairwise/NativeCylindricalAdmissibleFamily.lean), using `freeRegion ⊆ closure freeRegion`. It gives equality with the same baseline endomorphism, not only equality of a planar block. |

### The finite enumeration still needs to be attached

The family theorem takes explicit finite data `C`, `p : C → N₀`, `q : C → N₁`, equality `j₀ (p c) = j₁ (q c)`, tangent complements, and coverage of **every complete family chord**. The most direct index type is

`C := HamiltonianChord base L₀ L₁`.

This is finite by the selected-height theorems above. Choose `p c` through the actual lower embedding range at `c.val chordStart`. Choose `q c` through the actual upper embedding range, using the literal zero-Hamiltonian constancy of `c` to identify its upper-boundary value with that same point. Then:

1. Both chosen embedding images are the same original chord point, giving `hx`.
2. The retained incoming/outgoing transversality theorem supplies `hTrans` at those exact preimages.
3. For an arbitrary member chord `g`, take `c = F.chordEquiv b L₀ L₁ g`; `chordEquiv_val` gives `hCover` without changing the path.
4. The protected-chord theorem gives `hEnd` for every real time in `[0,1]`, after viewing that time as `ChordInterval`. The inverse chord equivalence can express a baseline chord as a family chord when required.

These are geometric and carrier attachments, not additional analytic assumptions. They have not been packaged into a new theorem in this contribution. No imported source in the claimed `CobordismFixedBoundary*`, `MixedStage*`, `StageRegularity`, or continuation-data lanes was edited for this review.

An ordinary-family specialization would produce Fredholmness for the **sections constructed in that same application**. It could then supply the Fredholm premise of `ActualFamily.universal_surjective_of_fredholm` in [NativeCylindricalAdmissibleUniversal.lean](../../JainFirst/Pairwise/NativeCylindricalAdmissibleUniversal.lean), while retaining the same frame, tube, section, strip and family member. Existence of one such section does not identify it with an arbitrary independently supplied spatial section. The current universal theorem remains explicit about its supplied native section and the Fredholmness of its own linearization.

## The order of the single weight choice

`CylindricalGraphFredholm.exists_joint_count_spectral_weight` in [CylindricalGraphFredholmWeight.lean](../../JainFirst/Pairwise/CylindricalGraphFredholmWeight.lean) already chooses one **initial** positive weight for all baseline ordinary outgoing stages, all proper incoming stages, and the unchanged original compact spectral realizations. It does this by intersecting finitely many actual analytic intervals with the compact spectral window. The literal `ordinaryCountWindow` in that file still uses baseline `actualSharedData`.

For the supported family, the corresponding order would be:

1. Retain the original references, height, compact end carriers, endpoint nondegeneracy and finiteness.
2. Choose the geometric window and the actual supported families, before parameters and strips.
3. Attach the family theorem above for each required stage and both test profiles, obtaining an interval uniform over its entire Hilbert parameter set and all its strips.
4. At the point of initial weight selection, intersect those finitely many stage/profile intervals with the original compact spectral windows. When comparison and homotopy sections are included, their required windows must be incorporated in this same selection or proved to contain the retained weight.
5. Retain the resulting single positive `δ`, original compact gaps and their exact `EndSpectralRealization` witnesses throughout all downstream constructions.

There is no need to intersect over individual Hilbert parameters: the native family theorem has already made its interval uniform over them. There is also no permission here to shrink an already retained downstream `δ`. The proved compact spectral-weight node refers to the same retained family and gaps; a bridge for a previously fixed weight would have to prove actual admissibility of that weight.

## The distinct moving-boundary and homotopy attachments

The new [NativeCylindricalAdmissibleWindowContinuation.lean](../../JainFirst/Pairwise/NativeCylindricalAdmissibleWindowContinuation.lean) constructs genuine `ContinuationData` by composing the same `F` with a smooth field `b(s,t)`. Its `joiningContinuation` retains the full original coefficients on its negative and positive collars. `domainContinuation_mem_commonWindow` and `joiningContinuation_mem_commonWindow` prove confinement for the original complete endpoint chords and moving test-graph tracks.

Those statements concern the actual equation and its geometry. A moving-boundary continuation strip is not an ordinary strip for a fixed member `F.data b`: both the coefficient field and the lower brane can depend on the longitudinal variable. Thus `exists_mixedStageCobordismRelativeFamilyUniformLabelSections` does not apply to it merely by adding `s` to the parameter index.

The next paper-specific obligations are:

| Required attachment | Existing reusable source and exact remaining work |
| --- | --- |
| Straightening of the original native moving strip | [PlanarGraphContinuation.lean](../../JainFirst/Floer/PlanarGraphContinuation.lean) constructs the literal vertical shear, graph interpolation and collar area identities. Attach the full cylindrical map obtained from `Φ_{-(1-t)ρ(s)}` to the original native continuation map and its equation, including the actual longitudinal and transverse correction terms. |
| Complete limiting paths and boundary planes | Prove the limiting parametrized full end paths of that straightened map and the exact action of `dΦ` on its two original boundary tangent bundles, using the fixed limiting track values and ordered ends. Pointwise selected crossings alone do not supply these plane identities. |
| Native nonlinear section for the same cylindrical problem | `spatialSection_realized_of_continuationCoefficients` in [HamiltonianImageContinuationWeightedSection.lean](../../JainFirst/Pairwise/HamiltonianImageContinuationWeightedSection.lean) proves smoothness, the actual derivative and equality with the weighted physical continuation residual, given an actual spatial tube, bounded finite-feature background and exact coefficient identities. Construct and identify those inputs for this planar-times-sphere cylinder with its straightened branes. Existing [trine continuation tubes](../../JainFirst/Pairwise/HamiltonianImageContinuationNativeWeightedTube.lean) concern the specific compact trine/equator pair and are not an attachment for these noncompact cylindrical branes. |
| The actual derivative and its Fredholm realization | Identify the full completed derivative of the same section, its limiting coefficients and native boundary planes. Prove the actual conjugation induced by `dΦ` on the retained weighted source/target spaces, then apply the generic analytic theory at the same `δ`. Neither the nonlinear residual theorem nor confinement alone proves Fredholmness. |
| One comparison/homotopy weight | Cover the required comparison directions and the whole long-neck homotopy with the exact native end operators, using the retained complete end paths. Establish the required common admissible interval before its final weight choice, or prove that the already retained original weight lies in it. |

The names of existing moving-plane index theorems should not obscure the remaining attachment. For example, `exists_stripEuclidean_movingBoundary_frame_index` in [StripEuclideanMovingBoundaryFrameIndex.lean](../../JainFirst/Native/StripAnalysis/StripEuclideanMovingBoundaryFrameIndex.lean) starts with the actual Euclidean boundary planes, their decay, and Fredholmness of the completed operator. It preserves those objects and their index; it does not construct the manuscript's moving-brane native section from a planar shear.

The present same-family continuation also does not identify independently selected regular ordinary-stage data with members of `F`. That comparison is a separate retained-data attachment. Regular parameter selection, diagonal-end regularity, compactification and gluing remain separate from this Fredholm frontier.

## Review outcome

The ordinary supported-family attachment has a concrete native theorem and available geometric suppliers. It is the next tractable reduction to existing analysis. The full action remains **Open** because the selected cylindrical moving/homotopy sections, complete end-plane attachments, derivative conjugations and joint weight coverage still need to be constructed. This review found no discrepancy requiring a manuscript correction and changes no Lean source, action statement, dependency edge, status or frozen layout.
