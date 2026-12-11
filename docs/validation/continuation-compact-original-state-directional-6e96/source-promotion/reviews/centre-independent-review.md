# Independent source review: original compact physical directional operator

## Result and exact scope

**PASS for the mathematical construction and the inspected production APIs of the supplied compact-centre theorem. This is a source-only review.** I independently read all 513 source lines, both private proofs, the public contract, the complete author review/provenance, and the relevant production definitions and proofs. I found no concrete mathematical or inspected API blocker in this frozen candidate. No Lean, Lake, native linter, fresh replay, or declaration-origin audit was executed for it.

The result is scoped to the supplied original centre chart and its declared construction certificates. It does **not** attach itself to an arbitrary state retained by the final Sard witness. The latter keeps an arbitrary state `x` and a parameter that need not be the chart's centre parameter. Neither `x = 0` nor equality of those parameters is available from that witness. A same-state construction or an exact same-state operator conjugacy remains a separate obligation. The complete `continuation-maps--breaking-sliced-inverse` action remains Open.

Reviewer: `evidence_review`. Author: `witness_geometry`. Source bytes were not changed.

## Immutable material reviewed

- Source commit: `0eff3b9199c229c689b229a347430281b88ddf7c`; tree `b0f1c6f0c8e9aa4334b6b3a38c45fa6b5fc8e082`; direct parent `551cb82a87ec6178b5e49f7507a0c38205c7b2f9`.
- [Complete source](https://github.com/gexahedron/unit-vector-flows-lean/blob/0eff3b9199c229c689b229a347430281b88ddf7c/docs/research/continuation-readout-retention-6e96/compact-physical-directional-candidate/JainFirst/Pairwise/NativeCompactPhysicalOriginalDirectional.lean): 30,576 UTF-8 bytes, 513 LF; SHA-256 `0feff6e57e3bb0fd9915e8ccc4b03637a5bade4d1dc6cf022ad29dd4b7382a25`; Git blob `a33c5755f8abfa982b84c395875b821641537767`.
- Author `PROVENANCE.json`: 10,069 bytes; SHA-256 `43f16524c85980eabea827724a84c422e2ceeef70b18b102426a2239c95c3249`; blob `5e9d34b6d3174e96bebfcc0653df7d4e9d061863`.
- Author `REVIEW.md`: 9,646 bytes; SHA-256 `2af8c63f51f6ab0ac8dd678bd55c6271125c4189a99400b0db7b05b79b52794e`; blob `3ffa34daf6439f6c01034e38be42e52167f4931d`.
- The immutable commit API reports exactly those three research additions. It introduces no logical production source, manifest, audit, workflow, or blueprint mutation.

The author's 20 production inputs were each fetched in full at `916e927b6bdb9dde0f3dc155eb1594edf171711c`, rehashed independently, and matched by Git blob, SHA-256, size, and line count. I then checked their actual membership at the candidate commit rather than assuming that a later production reference described the candidate's imports. Five complete nonrecursive Git trees were independently reconstructed from their entries and matched their advertised object IDs:

| Tree | Exact Git tree | Entries |
|---|---|---:|
| Candidate root | `b0f1c6f0c8e9aa4334b6b3a38c45fa6b5fc8e082` | 17 |
| JainFirst | `6d8af793d64003736cbcf99249ec2a76c418d405` | 927 |
| Pairwise | `dd19e9c6fe8cd12af201e92a9765904ce3bb205e` | 2,863 |
| Native | `3a3b336c2fdb15d6b7488524c1d2c5764c99cc24` | 341 |
| Native/StripAnalysis | `17e98665059568a1680e30e44dee7f30063c70de` | 247 |

All five responses were explicitly untruncated; all 20 candidate input blobs and sizes match the pinned production inputs. This is an exact check of the inspected inputs, not a claim to have recomputed the complete transitive compiler import closure. An initial large recursive-tree request failed at transport and supplied no evidence; the successful bounded tree checks above are the evidence used.

## Source-written inventory and binder review

| Kind | Expected source-written declarations |
|---|---|
| Public theorem | `JainFirst.Pairwise.NativeSelectedContinuationFredholm.actualCompactRetainedChart_directional_rightInverse` |
| Private theorem helpers | `actualNormalizedEnd_directional`; `actualNormalizedEnds_directional_rightInverse` |
| Public definitions / structures | None |
| Source-local instance commands | Nine: two anonymous `Fact ((1 : ℝ≥0∞) ≤ 4)` instances and seven named feature/jet normed-space, finite-dimensionality, and properness instances |

The two new helper statements put their coefficient record, geometry, end attachments, spectral slope and surjectivity assumptions directly in the declaration. The public theorem likewise declares the original family, parameter, two full Hamiltonian chords, brane embeddings, spectral certificates, full end jets, `S`, `C`, `Ft`, tail certificate, `T`, `l`, side/tangent data, and `hOnto` in its own telescope. I found no proof-only section hypothesis silently relied on without retention. The outer model parameters occur in the concrete types; the exact retained class telescope still awaits compiler inspection. The namespace opens `Analysis`, so its `HilbertParameters` spelling resolves in the intended namespace.

The source also contains proof-local typeclass lets: `CompleteSpace E`; `SMulCommClass ℝ ℝ Feature`; three finite-dimensionality lets inside the feature-jet instance; and `Nonempty Target` in the copied geometric proof. The author's `proof_local_instance_declarations` field lists only the first of these, so that field is not an exhaustive list of all proof-local typeclass lets. This documentation incompleteness does not change the theorem. Any future audit must enumerate actual origins, including generated instance bodies, rather than use that short field as an exhaustive declaration count. The nine source-local commands are not an asserted actual-origin total.

## What the public theorem actually returns

For the supplied coefficient record, a single bounded raw symbol `M₀` is selected before the slope. Its full almost-everywhere formula is

```text
M₀(z)(q₀,qₛ,qₜ) = qₛ + C.statePrincipal(z)(qₜ) + C.statePotential(z)(q₀).
```

The theorem retains the literal completed equality `stripJetOperator δ planes 4 M₀ = L` and derives the longitudinal-slot identity `M₀(z)(0,v,0) = v`. For every real `a` with `|a| ≤ δ`, it then returns Fredholmness of `stripJetOperator 0 planes 4 (stripDirectionalSymbol M₀ a)` and a bounded right inverse into the exact unweighted completion with the same `planes`. The right inverse and the auxiliary tail depths may depend on `a`; the theorem does not assert a uniform inverse norm across the slope interval.

`hOnto : Surjective L` remains an explicit regularity input for this particular original weighted centre derivative. No directional Fredholm or inverse premise is added. The two original admissible-weight certificates supply the same positive `δ` strictly below their actual endpoint gaps. The proof neither shrinks that original weight nor substitutes a different chart or Hamiltonian.

## First private helper: invertibility of each actual normalized end

`actualNormalizedEnd_directional` consumes the exact `NormalizedEndAttachment δ P₀ P₁ Jp Zp`, together with the actual bounded end symbol and its full three-slot formula. I checked its argument order against `signedPhysicalEnd_isInvertible_of_exactNormalizedChord` and against the existing `NormalizedEndAttachment.signedInvertible` proof.

The helper derives normalized almost-complex smoothness from the actual gauge, its inverse, and the principal-intertwining equality. For the requested slope it obtains transversality from `F.transverse a (ha.trans_lt F.retained_lt_gap)`. This proves `|a| < gap` from `|a| ≤ δ < gap`; no new gap selector is used.

The physical-end theorem receives the stored symplectic form, normalized almost-complex path, both exact normalized trace planes, their Lagrangian certificates, all four forward/inverse boundary maps, and the same actual gauge. Crucially it receives **both** `F.principal_intertwines` and `F.potential_cancels`, as well as `Jp`, `Zp`, and the complete symbol formula. Thus the normalization is justified by the actual Hamiltonian variational gauge. It does not assert that the physical limiting potential is zero. The omission of `ProperSpace E` is scoped only to this helper and matches its finite-dimensional end-operator use.

## Second private helper: the global directional Fredholm proof

### Exact coefficient selection and quantifier order

`C.exists_exactStateOperator` supplies `M₀`, the full raw first-jet formula and the literal equality with `L`. `C.exists_stateCoefficient_bound` supplies bounds on the actual principal and potential. The longitudinal-slot identity follows by applying the full formula to `(0,v,0)` and linear-map zero laws; it is derived rather than assumed.

`C.exactTimeReference` is applied separately at the two genuine full limiting feature jets. I checked this API and its `stateCoefficient_limit_of_fullBackground` input: the limiting feature belongs to the closed range of the original bounded background, the principal and fibre derivative of the zeroth coefficient are smooth there, and their **sum** of norm differences has the same exponential tail. The reference symbols are

```text
Jend(p,t) = C.principal(a₀, β(p,t), 0)
Zend(p,t) = fderiv (x ↦ C.zeroth(a₀, β(p,t), x)) 0.
```

Both actual end symbols `B p`, their norm bounds, the actual strip symbol `M₀`, and the reference coefficient tails are chosen before `intro a ha`. The endpoint inverses are then obtained for every slope from the first helper. The proof does not choose a new endpoint coefficient for each slope and later assert that those choices agree.

### The nonzero potential and scalar shift

For a fixed allowed `a`, the proof defines

```text
Sa(z)   = C.statePotential(z) − a • id
Za(p,z) = Zend(p,z.2) − a • id.
```

These are the literal zeroth coefficients of the shifted strip and end symbols. `stripDirectionalSymbol_ae` subtracts `a • q.1`, with the same sign as the stated `Sa` and `Za`. The candidate proves both full raw formulas using the actual AE equations. It bounds the added scalar by `‖a • id‖ ≤ |a|`, so the resulting potential bounds are the original bounds plus `|a|`.

The cancellation used for the tail is the exact continuous-linear-map identity

```text
Sa(s,t) − Za(p,(s,t)) = C.statePotential(s,t) − Zend(p,t).
```

The production full coefficient-pair tail therefore controls the potential difference unchanged. Principal convergence is extracted from the other nonnegative term of that same bound. The proof does not discard the potential, replace the full chord by a constant point, extrapolate a central-window bound, or require the actual strip residual to vanish globally.

### Actual moving traces, signed tails, and compact core

I checked the complete `exists_signedContinuationTimeEndFrame` parameter list and the signed-depth conversion API. The candidate passes the actual `Proj`, exact limiting `ProjEnd`, their idempotence, the original ranges `planes`, and their derivative/tail estimates. Its scalar normalization parameter for this global unweighted problem is `0` on either end, while `Za` already contains the requested directional shift. The proved `stripDirectionalSymbol B₀ 0 = B₀` eliminates the second zero shift; it does not erase the nonzero `a` already inside the symbol.

The returned frame is built beyond the depth obtained from the actual potential-difference tail. The retained inequality `depth ≤ F.depth` is used in the correct direction to apply that tail on the full final signed region. `F.covariantDefect_of_actualPotential` takes the actual `Sa`, the returned exact `F.potential = Za`, the actual/end bounds and their exponentially small difference. It derives both forward and reverse full zeroth-order correction estimates. No desired commutator estimate is an input.

The auxiliary compact core comes from one actual Lagrangian trace plane and the compatible almost-complex structure at `(0,0)`. Its use in `continuation_isFredholm_of_exactSignedFrames` is at weight zero. It supplies an auxiliary interior inverse for the parametrix, not an additional restriction on the original `δ`. The global call keeps the actual pointwise principal, the same moving planes, `Sa`, the literal shifted `M₀`, the two genuine signed frames, and both full covariant defects. Its result is precisely Fredholmness of the requested weight-zero directional operator.

## Original weighted surjectivity is transferred by the correct production map

I read the directional source and target definitions, their AE formulas, the exact intertwining theorem, dense-range proof and right-inverse theorem in `StripDirectionalGauge.lean`. For weights `δ` and `0`, the multiplier is `exp(a*s − δ*|s|)` and the raw first jet includes the genuine longitudinal shear `qₛ + a*q₀`. The inequality `|a| ≤ δ` gives the stated bounded source map while multiplication by the positive ratio has dense range in the finite-exponent target.

The production intertwining equation has orientation `D_a ∘ source = target ∘ D_δ`, using the derived longitudinal-slot identity. Since `D_δ = L` and the supplied `L` is onto, the range of the target multiplier lies in the range of `D_a`. Fredholmness makes the latter range closed; target dense range then gives surjectivity, and the production Fredholm right-inverse API yields the bounded right inverse. The candidate supplies `p = 4` and `p ≠ ∞` correctly, and finite dimensionality supplies completeness.

This proof uses neither an inverse of the decaying weight multiplier nor an isometry claim for the weighted translation. It preserves both original boundary trace planes throughout the source closure.

## Public geometry is the same actual compact construction

The segment from `dsimp only; intro hPlanes hbg hRead` through the production endpoint certificates is exactly **9,407 bytes**, SHA-256 `340ca5ac7df191bf10f52aa1b8dd4c808c8b036ad8aebdf4309dc511752eecf5`, found byte-for-byte in the pinned `NativeSelectedContinuationFredholmCompactActual.lean`. I independently reconstructed that comparison. The final call is changed to the new all-slope helper, with the explicit original `hOnto`.

I also read the production geometry APIs used by this segment rather than relying only on the textual match. The public hypotheses retain the original `S`, `C`, `Ft`, its certified tails, the exact compact tube `T`, full radius readback, original `l`, the same full native input/output chords and their `chordFlow P 0` spectral realizations. `hPlanes` identifies the actual trace planes, `hbg` identifies the entire feature first jet, and `hRead` holds throughout the original fibre ball. None is replaced by a support-only equality.

At each boundary, the original `hSides` and `hSide₀/hSide₁` supply membership and the exact tangent pullback. The Lagrangian proofs use the literal `cobordismFixedBoundary_embeddingBrane j₀/j₁` and the actual frame; equal supports are not treated as equal tangent presentations. The common decay rate is obtained from the full original end jets. The two endpoint constructions retain the actual full Hamiltonian chords, actual frame tails, and the true Hamiltonian variational columns. Their finalization transfers the actual principal and the derivative of the actual zeroth coefficient to the same `C`.

I checked the sign convention: the positive longitudinal end uses the input chord/Pplus and the negative longitudinal end the output chord/Pminus; the `!p` frozen-feature indexing matches production `exactCompactOneEnd` and its `SignedResult`. This is the same convention as the byte-identical compact geometry proof.

## Required scope boundary: centre versus arbitrary retained state

The stronger compact chart constructor produces a chart with `centreParameter = a₀`, `centre.map = u.map`, the exact coefficient record, and the retained readout geometry. Its `state_derivative` and coefficient `linearization_eq` concern the derivative at fibre state zero and the centre parameter. Merely possessing those centre facts does not identify a derivative at another state and parameter.

I separately fetched and read the actual `NativeRegularAt` definition at this candidate. It says that there exist a retained chart `C` and a state `x` with `(x,q.1)` in its state domain, `x` in the tube core, `C.tube.map x = q.2`, section value zero, and Fredholmness/index/surjectivity of `fderiv (y ↦ C.sectionMap (y,q.1)) x`. It contains no equation setting `x` to zero and no equation setting `q.1` to `C.centreParameter`. The preserved physical map/zero homeomorphism alone does not identify those two analytic derivatives.

Accordingly, this review accepts the stated centre theorem only. To use it for the final original selected solution, a caller still has to retain a genuine chart centred at that **same represented solution** with the needed certificates, and transfer the same-state full operator and regularity through an actual bounded coordinate/frame conjugacy for the requested slopes; or otherwise prove the required centre equalities from stronger retained data. Choosing a fresh convenient chart and silently substituting its derivative is not established here. The original selected weak witness is not retroactively strengthened by this source.

The additional source pins used to verify this boundary are:

- `JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean`: 6,207 bytes; SHA-256 `a890351859b165d005e9bb197bccbdf182eb96ca280d88a68dff553f7907d507`; blob `e6ac72bb7723d640fb5fe5ea4841f2f9a5a6653d`.
- `JainFirst/Pairwise/NativeSelectedContinuationRegularityPaper.lean`: 9,307 bytes; SHA-256 `ea41dbd118f49144389421bf086fd2a7de0f87168e071e2b0fcfaaf15bfa15db`; blob `437a71684247b54cfaacb09e9cc534dbdb2c4a0a`.

Both were fetched at the actual candidate and matched its complete Pairwise tree entries.

## Elaboration, acceptance, and promotion limits

The checked statement is internally coherent and the inspected calls have the correct argument order, sign, model, coefficient and gauge orientation. I found no additional mathematical premise inserted to stand in for the desired directional Fredholm/right-inverse result. The original surjectivity and actual construction certificates remain explicit and meaningful inputs.

The new generic helper, local finite-dimensional typeclass synthesis, shifted `Lp` representatives, proof-local instances and public concrete theorem still need Lean elaboration and strict linting. The candidate's existing option budgets were read as source; this review does not change them or predict their sufficiency. A later fresh audit must check the actual exported full telescope, the two actual private types, all generated origins/bodies, closedness, safety and axiom closure. A source scan or exact production-segment reuse does not replace that gate.

No code, manifest, controller, existing source, selected witness, packet or archive was modified in this review. No full job, inherited receipt inventory or opaque archive is included in this report. The theorem is ready for an isolated compilation proposal subject to the normal complete declaration audit and to preserving the centre-only scope described above.

## Complete inspected production input pins

Every row below was rehashed from the complete source at the pinned production reference and matched to the same blob and size in the actual candidate tree. The links resolve to that immutable candidate's production files.

| Production path | Bytes | SHA-256 | Git blob |
|---|---:|---|---|
| [JainFirst/Pairwise/NativeSelectedContinuationFredholmCompactActual.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/0eff3b9199c229c689b229a347430281b88ddf7c/JainFirst/Pairwise/NativeSelectedContinuationFredholmCompactActual.lean) | 17414 | `81488c331a0eda17348b58d15f72c8577f7717a403f0f11cc85cac37b96f9106` | `1cd79355bc166df1a5c7a2660b6900994665c01b` |
| [JainFirst/Pairwise/NativeSelectedContinuationFredholmCompactOneEnd.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/0eff3b9199c229c689b229a347430281b88ddf7c/JainFirst/Pairwise/NativeSelectedContinuationFredholmCompactOneEnd.lean) | 9614 | `411fc07174967e229bbfbc607dbe5e768ba9bb951acd7ded646d81dd793f505b` | `aaaa25de55bf2e49bc2d91da8c5b37556ad67aee` |
| [JainFirst/Pairwise/NativeSelectedContinuationFredholmCompactOneEndFinalize.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/0eff3b9199c229c689b229a347430281b88ddf7c/JainFirst/Pairwise/NativeSelectedContinuationFredholmCompactOneEndFinalize.lean) | 9669 | `a61320a1b53f44d2db035e99be2e1b5f090fa95778074fc3ea7796435af53b13` | `acd1ba451048f74c4c66b9348896c384894b82ac` |
| [JainFirst/Pairwise/NativeSelectedContinuationFredholmCompactEndAttachment.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/0eff3b9199c229c689b229a347430281b88ddf7c/JainFirst/Pairwise/NativeSelectedContinuationFredholmCompactEndAttachment.lean) | 9129 | `5097cd33d4465aa22edb20611097c56751a461ebeeea8daab992dcae0050b36e` | `5d1a4a43566c41be9b08487d5a3538ebb81641d0` |
| [JainFirst/Pairwise/NativeSelectedContinuationFredholmCompletedFredholm.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/0eff3b9199c229c689b229a347430281b88ddf7c/JainFirst/Pairwise/NativeSelectedContinuationFredholmCompletedFredholm.lean) | 8623 | `8f7fd4053e924d6ed00d395e834407f8b9e9a7db954bc29da83b41094cba6a08` | `5481716598ff4eb174777297dcc7d8a84c0fa2b6` |
| [JainFirst/Pairwise/NativeSelectedContinuationFredholmNormalizedEndAttachment.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/0eff3b9199c229c689b229a347430281b88ddf7c/JainFirst/Pairwise/NativeSelectedContinuationFredholmNormalizedEndAttachment.lean) | 3841 | `901eb04ff0e7e8f2b53deeb8c997b8a3335739b4e038807b3aa9a940de80d912` | `cee54077fc820e9baaf45e243128dc16cf399215` |
| [JainFirst/Pairwise/NativeSelectedContinuationFredholmSignedPhysicalInverse.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/0eff3b9199c229c689b229a347430281b88ddf7c/JainFirst/Pairwise/NativeSelectedContinuationFredholmSignedPhysicalInverse.lean) | 3694 | `55265e9ad71645ea817f4781c99069c8b9cde08b4bf7a35ce345690a4aba5c4c` | `a6ed67f47b0768227ba94e7abf72111ac9699876` |
| [JainFirst/Pairwise/NativeSelectedContinuationFredholmExactTimeReference.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/0eff3b9199c229c689b229a347430281b88ddf7c/JainFirst/Pairwise/NativeSelectedContinuationFredholmExactTimeReference.lean) | 5455 | `ecfabfb421f81189f4a7ed3bf5c7d80ff7a8862ce7098511ee43f9f2284284b7` | `8d360e65f13e7d542da9d366e88431e8a1b406c5` |
| [JainFirst/Pairwise/NativeSelectedContinuationFredholmCoefficientTail.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/0eff3b9199c229c689b229a347430281b88ddf7c/JainFirst/Pairwise/NativeSelectedContinuationFredholmCoefficientTail.lean) | 6236 | `310fdef3ddba143412c8f57bea2622ed3921f8686ba16d5ac605766a6725941e` | `f3a5871e9ee24e891e97ee7049ed0e04f7ae96ed` |
| [JainFirst/Pairwise/NativeSelectedContinuationFredholmActualEndFrame.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/0eff3b9199c229c689b229a347430281b88ddf7c/JainFirst/Pairwise/NativeSelectedContinuationFredholmActualEndFrame.lean) | 6464 | `cd09fcdbc8b84372341e2c9d3be81f7e9dabdb2b2468be28784c9a2807a0405e` | `579ed040e1cb1d77ba2e1dcb2163d4f977801359` |
| [JainFirst/Pairwise/NativeSelectedContinuationFredholmSignedTailFrame.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/0eff3b9199c229c689b229a347430281b88ddf7c/JainFirst/Pairwise/NativeSelectedContinuationFredholmSignedTailFrame.lean) | 12679 | `e17253f4d69923f825212658ffcb58fb417f4a1f56d6a658cad1147dffa4146b` | `953ebc884aef747a3da4e991ece935edd7f1d31a` |
| [JainFirst/Pairwise/NativeSelectedContinuationFredholmSignedTailActualDefect.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/0eff3b9199c229c689b229a347430281b88ddf7c/JainFirst/Pairwise/NativeSelectedContinuationFredholmSignedTailActualDefect.lean) | 3309 | `a2cf1caf67c5052818fd2c251a3525e699c95b547d9cf0e0d09dfede488009d9` | `9482c6d5f7ff17715c7282a2df99d873b1427ec7` |
| [JainFirst/Pairwise/NativeSelectedContinuationFredholmCompactCoreModel.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/0eff3b9199c229c689b229a347430281b88ddf7c/JainFirst/Pairwise/NativeSelectedContinuationFredholmCompactCoreModel.lean) | 2124 | `9ef8325cbf3a0532f992ed283266aa84e2f7f5b62ea9b03baa6537122d1138ec` | `7e1c8095056cfdb6ff923112205fbf2ed12837b1` |
| [JainFirst/Pairwise/NativeSelectedContinuationFredholmSignedGlobal.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/0eff3b9199c229c689b229a347430281b88ddf7c/JainFirst/Pairwise/NativeSelectedContinuationFredholmSignedGlobal.lean) | 12084 | `368bb4320dcab2fffc15410f962928a08dd9d54739933dacc2e53c8de2cbc51f` | `b4c7ad69dfc264c4ce313f75fef267881bcbf1c9` |
| [JainFirst/Pairwise/NativeSelectedContinuationFredholmLiteralOperator.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/0eff3b9199c229c689b229a347430281b88ddf7c/JainFirst/Pairwise/NativeSelectedContinuationFredholmLiteralOperator.lean) | 2833 | `d6276743882588bfb63b3b8de8a7890fd503e869a55a95b81fc2fa65a72f9db5` | `39f9be5481299633945de3eb6858a9322cd75a56` |
| [JainFirst/Pairwise/NativeSelectedContinuationFredholmChartData.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/0eff3b9199c229c689b229a347430281b88ddf7c/JainFirst/Pairwise/NativeSelectedContinuationFredholmChartData.lean) | 9084 | `f122b2bf17040c47972693cb082cfd610c189967053097c26772369e68bfe8c5` | `bf098ef285d0fa72d0b9c82ef3635f3facbc82fb` |
| [JainFirst/Pairwise/NativeSelectedContinuationFredholmCompactChart.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/0eff3b9199c229c689b229a347430281b88ddf7c/JainFirst/Pairwise/NativeSelectedContinuationFredholmCompactChart.lean) | 18676 | `b4d879f73e180cc88f9053001baf37a4c7e28069ea67e758280c81e97a00e885` | `f835569fd7ed49496180555ed532e1cb387913f2` |
| [JainFirst/Pairwise/NativeSelectedContinuationRegularityReadoutCompact.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/0eff3b9199c229c689b229a347430281b88ddf7c/JainFirst/Pairwise/NativeSelectedContinuationRegularityReadoutCompact.lean) | 11096 | `9df543c3dd2ca3e4bad4eef71ec4c26c2584df18fdff9067a5d629bb4b30dede` | `680dc6c3a47335117b7aade8c057232dec0f702c` |
| [JainFirst/Pairwise/CobordismFixedBoundaryTimeEndFrame.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/0eff3b9199c229c689b229a347430281b88ddf7c/JainFirst/Pairwise/CobordismFixedBoundaryTimeEndFrame.lean) | 13311 | `859ae600159167ccad6a51d97d17106fc8d1d9c5c31e3907270aa29798eb7845` | `7e9d35e7bc334997104a970feedbf761bbcee5df` |
| [JainFirst/Native/StripAnalysis/StripDirectionalGauge.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/0eff3b9199c229c689b229a347430281b88ddf7c/JainFirst/Native/StripAnalysis/StripDirectionalGauge.lean) | 17348 | `33f34cbd9f60741e18e7355dc24d18a6dc8ae298e9ac744f4c8e6d62496fe55e` | `c160b99b3aa89371478f240790f4bd87c4387d5e` |

## Reproducibility note

All byte counts and SHA-256/Git-object comparisons in this review were executed in the available JavaScript tool environment with known-vector-checked hashing functions. The local execution host was unavailable, so no native script or compiler execution is asserted. Public immutable file readbacks, complete bounded Git trees and the actual primary Lean sources support the findings above.
