# Original cylindrical directional Fredholm attachment

Status: **UNCOMPILED research source; independent source review pending.** No compiler, workflow, production source, selected witness, blueprint, or paper is changed.

The owner is `JainFirst.Pairwise.NativeCylindricalOriginalDirectionalFredholm`, 17936 UTF-8 bytes, 319 LF-terminated lines, SHA256 `2cee9fe7dc3d757078eb21884a38b37fca3e1175d6b116f538cec94bd71efd4a`, Git blob `052dbaeed8e0adf51daf0b526d16a50d76cbd17f`. It has one public theorem, no public definitions and no private helper declarations; it also declares one anonymous local `Fact (1 ≤ 4)` instance. Actual generated origin inventory and kernel checking are not inferred from this source inventory.

## Actual conclusion and quantifier order

`exists_cobordismFixedBoundary_originalSpectralDirectional_rightInverse` takes the original `CobordismFixedBoundarySpatialSectionData C` on its literal tube and moving trace planes. It first supplies a pair of bounded end symbols, indexed by the two ends. That pair is chosen before every slope `a`. Each symbol is identified both with the actual time-dependent physical end principal and with the same `C.principal` at its literal limiting background.

For every `|a| ≤ δ`, the same end symbols have invertible directional operators. The theorem then derives Fredholmness of

`stripJetOperator 0 P 4 (stripDirectionalSymbol C.centreSymbol a)`

on the original plane field `P`, and a bounded right inverse of this operator. The surjectivity input is the original weighted `C.linearization`; a directional inverse is not assumed.

The theorem does not choose a new section, tube, original weight, plane field, physical frame, chord or brane. The fixed compact comparison model is auxiliary to a parametrix at normalized weight zero. It never replaces the actual operator or its trace domain.

## Exact original inputs

| Input | Role and source boundary |
| --- | --- |
| Original `C`, original tube `T`, original `δ` | The derivative and both coefficient slots belong to this literal section. Its spatial-section structure is the zero-Hamiltonian CR construction. |
| Original `F` and `hCommon` | Identify the physical principal and a common symplectic model for the actual moving planes. |
| Actual lower/upper boundary membership and Lagrangian embeddings | Supply actual trace planes, smooth trace projections and the compact boundary frames. No tangent equality is inferred from equality of supports. |
| Actual smooth map `u`, positive original end rate `r`, constant physical faces, end readout jets, and matrix profiles | Supply full principal and zeroth-coefficient convergence, together with actual projection/derivative convergence at both ends. |
| Actual endpoint lifts `p,q` and their equalities | Identify the limiting planes in the same original physical frame. |
| Complete end chords `g b`, point equalities, retained gaps, and `EndSpectralRealization` for the exact embedding branes and identity flow | Supply every allowed directional end inverse. Their conversion from a selected-family certificate is not performed here. |
| Original weighted onto proof `Surjective C.linearization` | Supplies the directional right inverse only after Fredholmness has been derived. No index-zero or regularity-to-index shortcut is used. |

All these are declaration-local explicit arguments to the public theorem. There are no proof-body-only section hypotheses to be silently omitted from its telescope.

## Proof and the zero-potential issue

1. Apply the frozen endpoint theorem at each end before introducing `a`. This produces one fixed `B : Bool → Lp ...`, the two exact principal readbacks, and the whole allowed inverse interval.

2. Use the actual common-principal and trace-projection APIs. The proof retains the production projection/plane derivation from `cylindrical_actualSection_directional_rightInverse`: the endpoint projections have the actual mfderiv ranges, transported by the supplied frame. The only change in that reused block is spelling the nondegeneracy proof as `hω.isNondegenerate` and explicitly qualifying the closed strip.

3. Use the actual background coefficient theorem to obtain bounded principal and exponentially decaying zeroth derivative `S`. Derive continuity of `S` on the whole closed strip from the smooth finite coefficient readout composed with the literal bounded background. A typed `MapsTo` fact fixes the composition domain.

4. Explicitly prove the end zeroth derivative is zero using
`cobordismFixedBoundary_limitZerothResidual_fderiv_zero C b t ht (hFace b) (hF b).1`.
The imported proof uses the exact zero-H section coefficient formula, the original tube/readout equality, the vertical derivative, and equality of mixed derivatives. Constancy of the physical chord alone is not used to discard a Hamiltonian Hessian.

5. Choose a compact comparison model from the actual compatible principal and actual Lagrangian plane at `(0,0)`, with `exists_continuation_coreModel_of_one_actual_plane`. That production theorem evaluates its auxiliary small-weight interval only at zero. It imposes no cap on the original `δ` and does not replace the actual plane field.

6. At a fixed allowed slope, define the actual shifted potential
`Sa z = S z − a • id`.
Define the end potential first as the **literal derivative of the same C at its limiting background, minus a • id**. The explicit zero theorem then identifies this with `−(a • id)` on the open strip. Thus the genuine shifted potential difference is exactly `S`, with its original exponential bound. The source does not postulate a small shifted potential.

7. Feed `stripDirectionalSymbol (B b) a` into `exists_signedContinuationTimeEndFrame` at normalization parameter zero. Its actual coefficient is `ds + J_end dt + Z_end v`. A separately proved AE/Lp identity removes a zero directional shift. Invertibility comes from the original endpoint gap at `a`, with no new signed compact-core inverse premise.

8. Derive both frame corrections through `SignedContinuationTimeEndFrame.covariantDefect_of_actualPotential`. The original actual potential and the true end potential are shifted equally; their difference remains the already proved small coefficient. Boundedness of the shifted potentials is derived from the original coefficient bound and `|a|`.

9. Apply `continuation_isFredholm_of_exactSignedFrames` at normalized weight zero, with the original actual principal, shifted actual potential, actual trace projections and the derived two-sided covariant defects. This produces Fredholmness of the literal shifted centre symbol. No generic Fredholm conclusion is supplied as a hypothesis.

10. The centre-symbol AE formula gives the exact longitudinal slot. The public identity `C.linearization_eq_centreSymbol` attaches original weighted surjectivity. The production `exists_stripDirectional_rightInverse` uses the bounded directional source map, dense directional target range and closed Fredholm range. It does not treat directional multiplication as an invertible gauge or translation as a weighted isometry.

## Remaining attachment and scope

This is a same-supplied-C zero-H cylindrical result. It is not yet an application to every endpoint in the nine selected continuation cases. The original selected-family spectra must still be identified with the exact `cobordismFixedBoundary_embeddingBrane` presentations and complete chords used here, preserving all tangent-space casts and the original weight. The actual family/profile fields must be projected from the same original constructor tuple.

The theorem does not handle a genuinely nonzero-Hamiltonian endpoint through a fictitious zero potential. Such a case requires the existing Hamiltonian-flow normalized-end attachment with its actual zeroth coefficient. It does not derive the translation kernel, kernel dimension, phase normalization, a uniform inverse norm over slopes/components, or the final glued inverse.

The prior endpoint source is itself uncompiled. The production API sources are pinned to main `916e927b6bdb9dde0f3dc155eb1594edf171711c`; this record is a source read and argument check, not evidence that the new import closure compiles. Future validation must include both new owners and a complete source-bound audit, together with every unaccepted prerequisite.

## Preservation and verification scope

The new commit is intended as a direct child of frozen endpoint checkpoint `4d481341d46a9820b878b977370f1173f2bacc70`. Only this separate research directory is added. The old endpoint bytes and all original production files remain immutable.

The source was assembled from exact public source and retained text while the execution host was unavailable. No native filesystem, cache, compiler or archive transfer was used. The publication checks will bind all new file byte hashes and Git blob IDs, direct parent/tree, complete additions-only delta and unique branch. Those checks establish faithful source preservation, not Lean acceptance.
