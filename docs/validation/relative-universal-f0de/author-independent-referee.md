# Author-independent referee: relative universal onto

Date: 10 December 2026. Reviewer: `/root/independent_referee`. Claim [#209](https://github.com/gexahedron/unit-vector-flows-lean/issues/209), PR [#212](https://github.com/gexahedron/unit-vector-flows-lean/pull/212).

**Status: pending compiler; source review only. No proof acceptance or blueprint promotion is granted by this document.** The reviewer authored none of the six implementation modules or their Audit. Earlier author and coordination reviews are inputs, not acceptance authority.

## Source boundary and verdict

I independently read the complete six-module implementation and Audit at published commit `a65d4a4fc498a6fbfd55adcee9a8bd1734dd89c8`, their directly used section/density/cokernel interfaces, the original action and its section/Fredholm predecessors, and the manuscript's relative-family paragraph. I found no mathematical scope defect in the intended conditional deduction. The current bytes are not accepted Lean proofs: the build monitor reports fresh failures in ParameterDerivative, TranslatedDirections and Surjectivity, with no completed owned Audit. Repaired bytes require an exact diff review and fresh validation.

The original action is pointwise at every native solution, every positive finite neck, every relative parameter, every ordered pair of complete chords, and every proper stage including the empty stage. The terminal theorem retains the actual `retainedData hQ W p s b`, the two opposite comparison families and selected member parameters, the full `HamiltonianChord` endpoints, the prescribed lower track, the original tube and weight. Its unrestricted stage variable includes all required proper stages; arbitrary `forward` includes both directions. There is no smallness condition on the original relative parameter. No weight, family, parameter, coefficient or second chart is selected in this deduction.

## Original-contract binding

The preserved `original-action.json` was independently compared, field for field, with the target node fetched from `blueprint/milestones.json` at baseline `30dfdad5fc88cc08436c3f1e4a98f24134aad287`. They agree exactly. Provider Git blobs: original milestones `860c33d3fe2fed48e4fc9ecb5a6188c68a306a2c`; preserved action `86655b04af36380a4f17062a4b684b2d8095a585`.

The same provider binds the seven reviewed candidate files:

| Module | Git blob at a65d4a4 |
| --- | --- |
| ParameterDerivative | `eaf098a02a3b7759b1ecc59c07bebd9c44ae93be` |
| TranslatedDirections | `0f64e81a59ddfdd103205cf9698f5842347e464c` |
| Surjectivity | `5b7202dbda0944c98b4ab5beef90634729662874` |
| Section | `b087ddd5bbe1b5f129fdd151e67af68b7e1f447b` |
| Actual | `c74bc64b6fa46fb049ce2132fa9f3d45e3120d7e` |
| GeometricFredholm | `ba1e508f15ec0265f5248c3b6484db8d77756586` |
| Audit | `c435072aeecdac18ca0bf9b5bf221f76022cbd1f` |

## Proof and statement findings

| Module | Independent finding |
| --- | --- |
| ParameterDerivative | The exact affine-line identity differentiates the literal translated datum, with both the neck gate and relative multiplier inside `effectiveTranslatedPerturbation`. The full moving-map and moving-frame expression remains under differentiation. Only the explicit direction `(0, dc)` fixes the neck. Pointwise differentiability is derived from the supplied original finite coefficients and local readback, not assumed as a transversality premise. |
| TranslatedDirections | The union of the two translated closed cores is compact and lies in the original open strip. Actual parameter directions and the localized test vanish outside that union. Boundedness of the original continuous weight on that fixed compact set turns uniform approximation into convergence in the actual Lp target. Overlapping windows are allowed. Translated maps are used as continuous maps for density, never as solutions of a different comparison equation. |
| Surjectivity | The cokernel argument uses the actual state operator's literal interior-test readout. Coefficient regularity, complex-square identity and frame continuity come from the same tube. The reused annihilator theorem takes the actual native datum and map, kills the covector on a nonempty visited open set, and invokes unique continuation on the connected strip. It does not assume the desired parameter surjectivity. Including the neck column lifts a state/relative preimage with neck increment zero. |
| Section | State and parameter blocks come from one `spatialRelativeSection`, with one background, coefficient pair, radius, completion and weight. Evaluating the prescribed gauge at the reference neck preserves the actual centre map. The conclusion is the literal full `fderiv`, not an auxiliary operator's surjectivity. |
| Actual | The nonempty free-core visit is derived for the supplied native round-trip solution. The two original comparison members, complete endpoints and moving tracks remain in its type. Nondegeneracy comes from the actual product symplectic form. |
| GeometricFredholm | `hGeo` is exactly Fredholmness of the fixed-relative-parameter state-plus-neck derivative of that same section. The state inclusion has finite-dimensional cokernel; composing it with the actual geometric derivative yields the original state operator. No independently chosen Fredholm block or additional state-Fredholm assumption enters the final statement. |

These source findings do not establish elaboration success. In particular, the native-solution, centre-map, background and readback binders must be present in the eventual emitted terminal types, not merely in the source's surrounding variable declarations.

## The finite-coefficient condition belongs to a specific retained construction

Joint smoothness of an abstract section alone does **not** imply the finite coefficient/readback package appearing in the terminal theorem. That package must be supplied explicitly by the retained parameter-sections construction; its existence cannot be inferred from a node name.

There is concrete source-level support for that intended boundary. I independently read the exact PR #173 sources at `b9cd2770ab2b6aaa0ac107a113eb9b21ccc2a14c`:

- `moving_coefficients_of_retained_readout` in `NativeRelativeContinuationSectionMovingCoefficients.lean` (Git blob `27a3237a94eff112cc7f6dd435a471aa44084e8e`) constructs exactly the required smooth G/F coefficients and principal/zeroth native readbacks, on the same full tube ball and `movingNeckNeighborhood`, with both unrestricted relative Hilbert coordinates.
- `MovingReferenceReadout` in `NativeRelativeContinuationSectionMovingReference.lean` (blob `7d0c34c4d37c88e4560ad8f96c42da9d87fead75`) retains the same tube, centre map, boundary planes and full ends, finite background and open domain.
- `exists_movingRelative_nativeContinuationSection` in `NativeRelativeContinuationSectionMovingAttachment.lean` (blob `ef80048bcd57012e9fc7eff55fb47b3eced98017`) constructs precisely `C.tube.spatialRelativeSection` from that C/background/domain/G/F tuple and the same cutoff radius `|p₀.1| + 3`.
- The selected cylindrical capstone (blob `8cd59791d9e0cbe9bf058570efe23cba828a235b`) preserves the manuscript specialization and requires the original endpoint spectral-rate certificates. This does not supply an arbitrary-reference construction at arbitrary weights.

Thus the input package is a recognizable part of the existing open parameter-sections obligation, rather than a new independent analytic premise. The prospective Conditional record correctly states it in full.

There remains a precise attachment boundary: the public `RetainedMovingNativeSectionAt` predicate exposes existential C/Ψ/L/B witnesses but does not export G/F or a literal equation identifying its Ψ with a newly constructed `spatialRelativeSection`. Two existential section witnesses cannot be identified merely because both exist. Conditional integration must retain one chosen tuple throughout or supply a genuine equality/coordinate-transfer theorem. This contribution has not compiled a consumer attaching that merged capstone. I have not accepted PR #173's compiler evidence merely from its merged status or PR description. Native completed-zero recovery, coverage and relative boundary charts remain the parameter-sections predecessor's obligations.

## Dependency and manuscript judgment

The original needs list omits `continuation-analysis--parameter-fredholm`. Its original statement is precisely Fredholmness at fixed c of the state-plus-actual-neck derivative on the retained completion; the new `hGeo` matches this scope. Adding that existing dependency accurately records a needed input. It does not prove the predecessor and does not justify an unconditional status.

The manuscript source at a65 has Git blob `4abf5fbc99229a6d8eac2d6201aad6423053d418`. Its displayed relative family fixes the selected members and has both positive multipliers at every positive finite neck. The reviewed derivative retains both factors and the same physical family. The argument is pointwise in the neck, with no uniform inverse estimate near zero or infinity; neither identity-face nor broken-face regularity is claimed. No manuscript correction is indicated by this source review.

Subject to fresh proof/audit success and exact-source review, **Conditional on the existing parameter-data, parameter-sections and parameter-fredholm producers, with the detailed same-witness requirements preserved**, is the honest prospective classification. A claim that these producers are already discharged, or that arbitrary independently constructed section witnesses are interchangeable, would not be accepted.

## Acceptance still pending

Audit source is designed to inventory six actual implementation origins, including private/generated declarations; require twenty exported heads of the expected declaration kinds and owners; emit their complete raw kernel types; and reject every recursive axiom except `propext`, `Classical.choice`, `Quot.sound`. Execution and complete output must still be inspected.

Before any promotion or merge, review the exact repaired sources and require all six implementation roots plus Audit to pass the unchanged common strict checker. Reconcile the original provider artifact, source head, compiler/controller identities, stable inputs, dependency receipts, every output companion/hash, complete declaration inventory and all twenty emitted types. Earlier failed runs, inherited cache hits and PR metadata do not accept new bytes. Final source and live blueprint diffs, including the proposed dependency/layout edit, remain unreviewed by this referee.

## Exact three-file repair review

After restoration of the primary checkout, I independently inspected the three implementation diffs against `a65d4a4fc498a6fbfd55adcee9a8bd1734dd89c8` and recomputed these repaired-file identities:

| Repaired source | SHA-256 |
| --- | --- |
| ParameterDerivative.lean | `eec03d4671c35a64580ed63b66ba4d2d057f81b94867c7bdc6308730c82af938` |
| TranslatedDirections.lean | `8381d45461ad8934cc078039ff47893ee68337c8988d122d1b159d2cb8f10304` |
| Surjectivity.lean | `09001ffd1e56c931d35a766b6c38dfd44707ae43adf4c0078efdff7cf7381a5a` |

`ParameterDerivative` now first proves equality of the whole parameter pair with `(p₀.1, p₀.2 + r • dc)` and transports the entire framed residual through that equality. It then applies the same residual affine identity at the fixed physical map, followed by frame linearity on E-typed local values. This addresses the reported tangent-fibre elaboration obstruction without changing the public derivative statement, its direction or its hypotheses.

`TranslatedDirections` adds an explicit `omit [FiniteDimensional ℝ E] in` to the off-support vanishing theorem. This removes the compiler-reported unused assumption and strengthens that helper's type; its support, actual datum, map and conclusion are unchanged.

`Surjectivity` normalizes the local `Bc`/`c` definitions and the continuous-linear/isometry coercions when applying `nativeComplex_readout`. This identifies two presentations of the same target transport. It changes neither the actual B operator nor any theorem statement or analytic input.

No new axiom, local assumption, family selection, completion, target or weight enters these repairs. `git diff --check` passes. **This is exact-byte source review only:** none of these repaired bytes has compiler/Audit acceptance from this reviewer. The next successful fresh run must cover all six implementation origins and Audit, and its full types must confirm the single intended public-type change above.

## Exact Section repair review after candidate 75215455

The next scoped run at `75215455505683decdd1b7db760ccf46581c9068` reaches Section. Its recorded strict results report passes for the three repaired modules above, then a Section error at the final map readout transport. Actual, GeometricFredholm and Audit remain blocked. These are partial compiler results, not acceptance of the complete contribution.

I read the raw Section diagnostic and independently reviewed the only subsequent implementation diff against that candidate. The repaired `Section.lean` has SHA-256 `cc4f4da15c0924bd0fe6a891dbb75bc6a01f52c0121af542ed55abecfe4eaee5`. Its failed `simpa only [← hMap₀] using hz` is replaced by a two-step calculation: first name the same gauge's readout with `S₀.map 0`, then apply `congrArg` to the entire weighted, framed Hamiltonian direction using the existing equality `hMap₀ : S₀.map 0 = u.map`. The same `S₀.frame`, exponential weight, translated datum and effective perturbation occur on both sides.

This repair changes no public statement, import, hypothesis, operator or retained witness. It addresses equality transport through the whole expression without rewriting only part of a dependent tangent-fibre expression. There is no source-level objection to publishing these bytes for fresh validation. **Compiler acceptance remains pending**, including the three still unexecuted implementation/Audit roots and exhaustive emitted declarations/types.

## Independent partial evidence readback for 75215455

I independently fetched the original provider's artifact listing for scoped run `48463230265`. Artifact `16363125729` binds source `75215455505683decdd1b7db760ccf46581c9068`, has 19,247,182 bytes, and has ZIP SHA-256 `dc6db8c32a6923a321dd1b5ff333737608bee912d9225e27364fc7eefcd966be`. The locally rehashed original ZIP agrees. Its embedded TAR has SHA-256 `6576a98f73b5dc169561954a6d4d81642a87ae39e6294e183215dfafb53ec457`; all 263 regular TAR members exactly match the extracted packet. No duplicate member, absolute/traversing path or non-file/non-directory member occurs.

I independently compared all 39 archived source/configuration files with Git at that exact source commit, checked all 33 module source hashes, and rehashed all 30 recorded logs and 174 recorded output companions. The receipts report 29 fresh strict passes (26 prerequisites and the three repaired owned modules), one Section failure and three blocked roots. Each successful command uses warnings as errors, records stable inputs and the pinned compiler identity, and supplies all six output companions. I also reconciled 258 fresh-import hash links and 306 borrowed-import receipt links. The compiler executable, borrowed project output bytes and external dependency bytes are absent from this small packet; their recorded hashes were not independently rehashed locally. These limits are retained in `independent-referee-partial-readback.json` beside the artifact. The three owned passes are authenticated partial evidence. **There is still no complete six-module/Audit acceptance, and the subsequently repaired Section bytes require a new run.**

## Prospective bounded-layout review

I independently reviewed the private candidate under `.lean-ci/relative-universal-f0de/layout-prospective`, while live blueprint metadata remained Open and unchanged. The candidate milestone and frozen-structure records differ only by appending the existing `continuation-analysis--parameter-fredholm` prerequisite to this action. They preserve its original title, statement, assumptions, selected witnesses and current status; all 790 peer records are identical.

The full layout-tree comparison finds exactly one moved node, the target's centre and three text baselines translated by `(0, +12)` SVG units; four existing incident routes with corresponding endpoint/control adjustments; and one new Fredholm-to-target route. Removing those five changed subtrees and the one added edge makes the entire remaining trees equal, including all 790 other nodes, all 2,336 nonincident routes, panels, areas, graph transform and viewport. The area file is byte-identical. The new arrow starts at the Fredholm ellipse's right boundary and terminates at the target ellipse's left boundary. The existing three incoming arrows and outgoing regularity arrow remain attached to the moved target.

I reran the unchanged `fixed_graph` and `validate_action_inputs` functions against that private candidate; both pass, and the rendered SVG exactly matches `candidate.svg`. I visually inspected `local-layout.png`: labels remain legible, the moved node does not overlap its neighbours, and the new route reaches the intended boundary. This is a bounded geometry review, not permission to promote a mathematical status before proof acceptance.

Reviewed candidate identities: frozen layout SHA-256 `f1c8d665b5dacf118f7fcd8ea90e193ae3fb47ca531684b68b63540f21327a85`; full rendered SVG `5b0cf08b534874b5c112bc1c07db3e0b23fcf621a05bca0d2a2351cc3a116a44`; inspected PNG `04ccbf55e2a1e1f7c8387f1925e5618e993083fa6bf058a1f1a08801dde8d6d0`. The eventual Conditional metadata, exact same-witness hypotheses, source-audit fingerprints and final live diff still require review after successful proof validation.

## Section warning cleanup after candidate 3a6ef173

The author reports that scoped run `48464891454` reaches Section and rejects an unused pointwise `change` under the strict warnings-as-errors policy. I independently inspected the next exact diff against published `3a6ef1732cab0b034d2255c613fb2b8dc65f6769`: it deletes only that four-line pointwise `change`, preserving the preceding almost-everywhere normalization, `filter_upwards` and both steps of the reviewed `calc`/`congrArg hMap₀` transport. No theorem type, premise, operator, weight or witness changes. The resulting Section SHA-256 is `8f18f76819e71200dbe12d28f2457be394196665d9cd064357c311c7ed9e91e2`, and `git diff --check` passes. Source review has no objection to publishing this warning cleanup for another fresh strict run; complete compiler/Audit acceptance is still pending.

## Inactive retained-coefficient consumer

I independently read and rehashed the research-only `RetainedCoefficientConsumer.lean` (`c22f7165eb2cbebb43d3367e4e0603690be1a94277448c435a35649902e3fff0`) and its contract note (`8a5133eb49184e7669772d70fb8577a5867b3d2875703fbdd49732b057cd82ba`). Its one selected reference and one coefficient construction define the section literally from the retained tuple; the implication from the exact same section's geometric Fredholmness stays inside that tuple's existential scope. This addresses the earlier existential-identification issue in the proposed construction. It preserves the manuscript specialization and original endpoint-weight certificates.

The draft correctly leaves the exact frozen-state/geometric Fredholm attachment, completed-zero recovery, native coverage and relative boundary charts open. I independently checked that the reference frame, compact tube and raw tube suppliers do not contain a Fredholm field to project. There is no source-level witness-reselection objection to this research design. It is outside the active manifest and Audit, has not been compiled, and contributes no accepted proof or blueprint status.

## Exact lower-track qualification after candidate e2c23144

The next scoped run reaches Actual after four owned strict passes, including the repaired Section, and fails at the ambiguous unqualified `movingLowerTrack` in the full-chord binder. I read the raw diagnostic and independently reviewed the two subsequent source diffs: Actual and GeometricFredholm each qualify that one occurrence as `NativeCylindricalSelectedComparison.movingLowerTrack`, with all original arguments unchanged. Their repaired SHA-256 values are respectively `a395cdc5c71df7c56346d19c1bc59fc074721397c1727227acfccdeb78e81091` and `619ee3148e343273eca02ec839b73c82daee08db1a4d588a608a02564fe95c6d`.

I checked that declaration's definition, the retained comparison `Family`'s collar/support fields, and `lowerTrack_chordStart`/`lowerTrack_chordFinish`. The qualified declaration denotes the original chosen starting lower graph at both round-trip ends. Both complete `HamiltonianChord` objects, the fixed upper brane, actual moving lower track and native strip remain unchanged. There is no carrier restriction, endpoint replacement, additional assumption or new selection. `git diff --check` passes. Source review has no objection to publishing these bytes; fresh Actual, GeometricFredholm and Audit results and the final exported kernel types remain required.

