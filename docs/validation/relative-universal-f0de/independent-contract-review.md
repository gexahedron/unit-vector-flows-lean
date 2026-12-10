# Relative continuation universal surjectivity: contract review

Date: 10 December 2026. Claim: [#209](https://github.com/gexahedron/unit-vector-flows-lean/issues/209). Contribution: [#212](https://github.com/gexahedron/unit-vector-flows-lean/pull/212). Original action: `continuation-analysis--parameter-universal-onto`.

## Review boundary and outcome

This is a source-level review of the six implementation modules listed in the [contribution manifest](../../../ci/lean/contributions/relative-universal-onto-20261210-f0de.json), based on repository baseline `30dfdad5fc88cc08436c3f1e4a98f24134aad287`. The submitted source commit must be taken from the corresponding strict-run context and compiler receipts. This document does not itself certify a compiler run or an axiom-audit success.

Reviewer `/root/coordination` is independent of the authors of `ParameterDerivative.lean`, `Surjectivity.lean`, `Section.lean`, `Actual.lean`, and `GeometricFredholm.lean`. The reviewer authored `TranslatedDirections.lean` and the audit module. Agent `/root/proof_audit` independently reviewed `TranslatedDirections.lean` and reported no mathematical or contract defect: the shift signs, fibrewise support argument, compact weighted estimate and literal closure-of-range conclusion preserve the intended inputs. That independent review remains source-level, with compiler validation pending. The audit's execution and emitted evidence also require independent inspection.

The current public conclusions preserve the actual round-trip equation, its original moving chart and the original weighted target. The original five-module chain proves surjectivity from Fredholmness of that precise state operator. The sixth module derives this state property from the exact state-plus-neck Fredholm conclusion of the existing `parameter-fredholm` action, on the same section. It adds no separate state-Fredholm premise. The original action remains **Open**: the existing geometric-Fredholm predecessor and the supplied original joint coefficient/chart realization are not constructed merely by naming them.

No discrepancy with the stated paper-facing action contract was found. This review compares the source with that retained contract and its physical readouts; it does not independently re-prove the manuscript. The remaining discrepancy is between a complete action and the currently formalized conditional application. In particular, the current blueprint dependency list does not explicitly expose the actual-state Fredholm attachment needed by the cokernel proof. Recording that dependency accurately is appropriate; weakening the paper's theorem or relabeling this implication as an unconditional theorem is not.

## Original contract

The [original action record](../../../blueprint/milestones.json) asks for onto-ness of the derivative in state, neck and both relative parameters at every native solution of the retained family `H_{τ,c}`, for every positive neck, every relative parameter, every required proper stage including the empty stage, and every ordered pair of complete chords. The selected members, comparison families, original positive weight, frames, boundary tracks and physical target must remain fixed. The identity face and broken faces are separate actions.

The public theorem `retained_moving_section_surjective_of_fredholm` quantifies over the actual `retainedData hQ W p s b`, both opposite comparison families and their original member parameters, the original round-trip lower track, and full `HamiltonianChord` endpoints on the starting graph. Its stage variable is unrestricted, so the implication includes every proper stage and the empty stage. Its `p₀ : ℝ × (HilbertParameters × HilbertParameters)` is arbitrary apart from `0 < p₀.1`; there is no smallness condition or newly selected relative parameter.

The theorem takes an arbitrary original weight `δ`. This is sufficient to retain the selected positive weight, but it does not prove that the state operator is Fredholm at that weight. That fact is the explicit `hFred` premise.

## Inventory of the twenty required public heads

Names below omit the namespace prefix. The namespace is `JainFirst.Pairwise.NativeRelativeContinuationUniversal`, except the seven `ParameterDerivative` declarations, whose namespace is `JainFirst.Unconditional.RelativeContinuationUniversal`.

| Module | Required public heads | Contract checked |
| --- | --- | --- |
| [TranslatedDirections](../../../JainFirst/Unconditional/RelativeContinuationUniversal/TranslatedDirections.lean) | `translatedDirectionSupport`; `isCompact_translatedDirectionSupport`; `translatedDirectionSupport_subset_strip`; `mem_translatedDirectionSupport_of_core` | The union of the two literal translated closed source cores is compact, lies in the same open strip, and contains either visited original core. |
| TranslatedDirections | `effectiveDirection_eq_zero_off_support` | The actual effective relative Hamiltonian direction vanishes outside that union. |
| TranslatedDirections | `exists_effectiveHamiltonianDirection_mem_closure_range` | An arbitrary localized Hamiltonian test on either visited core belongs to the closure of the actual relative-parameter range in the weighted target, assuming only its literal physical readout. |
| [ParameterDerivative](../../../JainFirst/Unconditional/RelativeContinuationUniversal/ParameterDerivative.lean) | `fderiv_apply_of_affine_line` | An exact affine-line identity identifies a column of an already differentiable full map. |
| ParameterDerivative | `translatedData_parameter_line`; `translatedData_residual_parameter_line` | The original two-parameter Hamiltonian family and native residual have their exact affine variation with `effectiveTranslatedPerturbation`. |
| ParameterDerivative | `fderiv_neckGauge_relativeDirection` | The full derivative's zero-neck, relative-only column has the original effective Hamiltonian readout; the neck-dependent physical map and frame remain inside the differentiated expression. |
| ParameterDerivative | `differentiableAt_neckGaugeResidual_of_coefficients` | The supplied original smooth coefficients and local physical readback imply pointwise differentiability of that same residual. |
| ParameterDerivative | `parameterBlock_relative_readout`; `parameterBlock_relative_readout_of_spatialCoefficients` | The actual completed parameter block has the corresponding almost-everywhere weighted relative readout. |
| [Surjectivity](../../../JainFirst/Unconditional/RelativeContinuationUniversal/Surjectivity.lean) | `surjective_relativeContinuation_derivative` | The supplied actual state block and the original relative columns are onto together, from Fredholmness of that state block and a nonempty actual free-region visit. |
| Surjectivity | `surjective_joint_of_relative`; `surjective_joint_fderiv_of_relative` | Adding the original geometric neck column preserves onto-ness, by inserting a zero neck increment into a state/relative preimage. The derivative conclusion uses the literal supplied section. |
| [Section](../../../JainFirst/Unconditional/RelativeContinuationUniversal/Section.lean) | `moving_section_surjective_of_fredholm` | The same original joint finite coefficients provide both the state block and the full moving parameter derivative of one `spatialRelativeSection`. |
| [Actual](../../../JainFirst/Unconditional/RelativeContinuationUniversal/Actual.lean) | `retained_moving_section_surjective_of_fredholm` | For the retained cylindrical round trip, the original geometric free-region theorem supplies the local visit. The same-state Fredholm premise remains explicit. |
| [GeometricFredholm](../../../JainFirst/Unconditional/RelativeContinuationUniversal/GeometricFredholm.lean) | `isFredholm_of_coprod_finiteDimensional` | Restricting a Fredholm coproduct to the original state domain preserves Fredholmness when the omitted domain is finite dimensional. |
| GeometricFredholm | `retained_moving_section_surjective_of_geometricFredholm` | The exact fixed-relative-parameter geometric derivative of the same original section supplies the state Fredholm property internally; the conclusion is the unchanged full derivative's surjectivity. |

## Same-operator checks

### Relative columns and the moving gauge

The exact family identity is

`H(T, c + r • dc) = (H(T,c)).perturbHamiltonian (effectiveTranslatedPerturbation T dc) r`.

Both the relative scaling factor and the original neck gate are inside the effective perturbation. The identity leaves the selected comparison parameters fixed. It is an equality of the original datum, not a comparison of zero sets or of independently chosen families.

The full parameter differentiation is performed with the neck-dependent physical map and frame still present. Only its explicit direction `(0, dc)` keeps those two functions constant along the affine line. Pointwise differentiability is derived from the same finite coefficient witness. Thus the proof does not silently freeze a moving gauge before taking the full derivative.

### State operator and target

In `Section.lean`, `L` is literally the supplied tube's `spatialLinearization` with the original `G` and `F` frozen at `p₀`. `moving_stateDerivative_native` gives its actual coefficient readout. The parameter block is obtained from `moving_section_jointAtCenter` for the same `spatialRelativeSection`, same coefficients, same background, same radius and same original weight.

The tube `S₀` is the original tube with its prescribed relative gauge evaluated at the reference neck. `relativeMovingTube_map_reference` identifies its physical map with the original native solution. This identity is used only to rewrite the physical readout; no independently constructed tube is asserted equal to `S`.

The final cylindrical declaration explicitly includes the section's native solution and readback hypotheses in its exported type. The reviewer identified the missing `include u hMap hBg hGnative hFnative in` prefix in the first `Actual.lean` draft; the author applied that correction before the five-module publication. This issue is source-resolved. Compiler/type-audit evidence must still confirm those binders in the accepted declaration.

The passage to complex source coordinates uses the existing real/complex target isometry. The state and parameter operators are transported by that same isometry. The state interior-test theorem consumes the literal `hL` readout; the coefficient regularity and frame continuity are derived from the supplied tube. The existing weighted cokernel theorem therefore applies to the actual operator, including the original lower-order terms and weighted completion.

### Localized density

The weighted closure step uses the existing translated-density theorem for the arbitrary actual datum, physical map and frame. A translated test map is used only to apply the original admissible family's density assertion. No translated map is asserted to solve a comparison Floer equation.

At a fixed positive neck, the two translated closed cores form one compact subset of the original open strip. The original continuous weight is bounded there. Uniform approximation therefore gives convergence in the actual weighted `Lp` target. The constants may depend on the fixed neck and weight. No uniform inverse bound as the neck approaches zero is asserted.

The proof permits overlapping translated windows. It uses a nonempty visit to either original core and its corresponding existing range identity. Neither disjointness nor pointwise surjectivity of the relative evaluation map is assumed.

### Actual cylindrical application

`Actual.lean` obtains the open visit from `translatedData_one_core_visit` for the original solution and the same original family. Nondegeneracy is derived from the original product symplectic form. The full endpoint paths and prescribed round-trip track are present in the input type. Both continuation directions are retained through the arbitrary `forward : Bool` and its opposite family.

Surjectivity of state plus relative directions already implies surjectivity after the neck column is included. This does not claim that the neck direction is an ordinary strip translation, does not subtract a translation dimension, and does not change the geometric parameter derivative.

### Existing geometric-Fredholm predecessor

The sixth module uses `moving_geometric_hasFDerivAt` to identify the fixed-relative-parameter derivative as `L.coprod Bneck`, retaining the same tube, coefficients and section. Finite stabilization makes `id.coprod 0` Fredholm. Since its composition with the state inclusion is the identity, the existing Fredholm composition equivalence makes that inclusion Fredholm. Composing the actual geometric derivative with the inclusion gives exactly `L`, after `coprod_comp_inl`.

Thus `retained_moving_section_surjective_of_geometricFredholm` consumes precisely the conclusion already assigned to `continuation-analysis--parameter-fredholm`. It does not assume an independently chosen operator or add a new public state-Fredholm premise. Its active source was independently reviewed at SHA-256 `ef8496df76ff78700dd1caf54711d9bdb63e1fcdad0273802fca13df2e5d99d4`; compiler evidence remains separate.

## Remaining original obligations

The smallest remaining predecessor attachment is the exact geometric Fredholm theorem for the same original section. The sixth module converts that conclusion to the state Fredholm property needed by the first five modules. The existing fixed-comparison universal-surjectivity theorem cannot supply this by itself: its state operator is attached to a different continuation datum. The current moving parameter Fredholm wrappers retain an actual-state Fredholm premise and are not producers of that premise.

Peer [#167/#168](https://github.com/gexahedron/unit-vector-flows-lean/pull/168) owns actual index attachment. The supplied-tube interop source inspected at `62078c2465040950d86876bb9da27bb90f6c407e` is an alternative prospective route: it retains one physical readout and one tube and identifies its literal joint section and state derivative before attaching the packet theorem. That peer source is not an accepted imported premise of this contribution and is unnecessary for the direct existing-predecessor implication. If used, it must be integrated with its exact witnesses and verified evidence; two independent existential charts cannot be identified merely because both exist.

The supplied finite joint coefficient realization and native chart correspondence remain the separately claimed parameter-sections work [#170/#173](https://github.com/gexahedron/unit-vector-flows-lean/pull/173). This contribution consumes that realization without claiming to construct a native chart cover, a relative boundary chart at zero, or a global regular parameter selection.

The original onto statement is at each native solution. It does not require this lane to reconstruct native zero homeomorphisms or recovery for arbitrary completed zeros; those are obligations of the supplied parameter-sections predecessor. The [remaining-obligation review](remaining-obligation-review.md) compares the original action and manuscript and gives the exact proposed prerequisite correction. Adding the existing `parameter-fredholm` dependency records a missing analytic input without changing the conclusion or witnesses. It does not discharge that Open predecessor. This contribution preserves Open status and makes no unconditional or completed-node-count claim.

The source does not assert onto-ness at `τ = 0`, where the relative directions vanish, or at broken faces. Those remain the identity-face and selected broken-component lanes. No paper correction follows from this source review alone; the formal dependency and evidence boundary need to remain visible.

## Validation and evidence review

The [audit module](../../../JainFirst/Unconditional/RelativeContinuationUniversal/Audit.lean) inventories exactly six implementation origins and twenty required public heads. It checks actual module ownership, export status and declaration kind. It scans every declaration originating in those modules, including private helpers and generated declarations, and rejects recursive axiom dependencies outside `propext`, `Classical.choice`, and `Quot.sound`. Required public kernel types are emitted in the audit evidence. These are intended checks until the audit itself has compiled successfully against the submitted source.

The independent source review of the [scoped validator](../../../tools/lean/relative_universal_validate_f0de.py) and [workflow](../../../.github/workflows/relative-universal-onto-f0de.yml) found no blocker. They pin the accepted dependency archive, compiler and common strict controller; classify changed source and its dependent modules as fresh; qualify inherited source/import/output hashes; and invoke the unchanged common strict check in a fresh owned namespace. Unexpected large fresh cones and configuration changes fail instead of starting an unreviewed full rebuild. The GitHub token is read-only, is not forwarded to the artifact storage host, is excluded from external cache subprocess environments, and is removed before project compilation.

A successful dependency restore or cache receipt does not establish mathematical acceptance. Publication or status changes must cite the exact source SHA, run/attempt, fresh implementation results, complete actual-origin audit output and independent review. Failed roots and blocked descendants must remain visible. At this review checkpoint there is no basis to mark the original action complete.
