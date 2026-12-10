# Independent review: ff988 interior and occupied compiler repairs

## Verdict

The three proposed source deltas pass independent contract and proof-purpose review. They repair explicit product-model notation, elementary constant arithmetic, and constant-integral simplification. They do not add a mathematical assumption or alter the original maps, density, scales, clock, labels, or conclusions.

Corrected compilation and exhaustive actual-origin acceptance remain pending. The diagnostic source checkpoint is `ff9880ed2826d713264a20664ff1f4270f3b2bff`, full28/55 workflow run `48558582025`. The complete raw log `5976dbf3c87fb397c6db880e0332c781616f94a3` was fetched and the relevant diagnostics independently inspected before this final receipt. It confirms the occupied volume factor at line 158, the helper's scalar goal at line 91, and the unknown notation projection at lines 110/126. The actual-interior one_mul change is a preventive repair of the identical copied expression; no separate diagnostic from that blocked consumer is asserted.

## Exact bindings

All paths are beneath `JainFirst/Unconditional/ContinuationLevelClass/`.

| Implementation | Old source | Proposed source |
|---|---|---|
| OriginalNativeInteriorDiscWholeMark.lean | `cb86c242551abcca2aac1032d8ee09a890d2d8bb` | `92b0201513956dbd1e55f06de5cbedcb6ed102c0` |
| OriginalMovingOccupiedUniform.lean | `5e6c40b282877672ada8bd25b77c9dd93e2e5f73` | `86dcb6a58ed290cbcd6151bfa2955c924345c541` |
| OriginalInteriorUnrepresentedWholeMark.lean | `c143abe8631677a775d09c711a3558e2ad0f4af6` | `998265810f7f400214302945b074f0161e50aae0` |

## Native interior disc helper

The complete delta consists of eight replacements of `IR.prod I` by `ModelWithCorners.prod IR I`, and the addition of `<;> norm_num` after the existing `field_simp [hr.ne']` in the private scalar identity.

`IR` retains its existing notation for the real-plane model. The fully qualified product constructor denotes the same intended product of that model with the target model `I`. It keeps the same model spaces, manifold, product graph, differentiability orders, form, almost-complex structure, and derivatives. It disambiguates the notation projection that the compiler rejected.

One occurrence is in the public smooth-embedding input. Consequently that source-level type text is not literally byte-identical; after this single explicit-notation normalization, the complete public theorem proposition is byte-identical. No successful old elaborated type is claimed for a declaration whose syntax failed.

The scalar assertion remains `(η/4)/(r/2)*r = η/2` under the already present positive-radius premise. The original denominator-clearing step is preserved; `norm_num` resolves the remaining constant arithmetic. The analytic gradient estimate and its constants are unchanged.

A mechanical comparison confirms that these eight notation replacements plus the one tactic suffix reproduce the entire proposed helper file exactly.

## Occupied and actual-interior volume comparisons

Each of the other files has exactly one source change: insert `one_mul` into the existing `simpa only` list for the affine-footprint volume identity.

The reported compiler goal contains the remaining factor `1 * volume.real (...)`, introduced by the constant-integral formula. Rewriting it by `one_mul` preserves precisely the existing real volume and squared signed-scale Jacobian. No footprint, integral, measure, source test, or mass estimate changes.

Both occupied public theorem propositions and the actual-interior public theorem proposition are byte-identical. The full files are reproduced by this single simplifier insertion in each case.

## Acceptance boundaries

All imports, public names, declaration kinds, owner modules, axiom guards, and the 28-origin / 55-public-head inventory remain unchanged. The earlier substantive mathematical reviews continue to apply to the same contracts; this note only reviews the listed compiler-directed deltas.

These source checks do not substitute for the corrected strict-warning build, the complete actual-origin axiom/type/body audit, or the original level-class-conservation contract. No branch or local source mutation was performed in this review.
