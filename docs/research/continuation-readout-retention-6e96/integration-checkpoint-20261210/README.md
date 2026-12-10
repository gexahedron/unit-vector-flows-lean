# Continuation sliced inverse: exact integration inputs

Status on 10 December 2026: `continuation-maps--breaking-sliced-inverse` remains **Open** under claim [#213](https://github.com/gexahedron/unit-vector-flows-lean/issues/213). The accepted phase/plateau and regional readout contributions are PRs [214](https://github.com/gexahedron/unit-vector-flows-lean/pull/214) and [226](https://github.com/gexahedron/unit-vector-flows-lean/pull/226). The further sources discussed below are independently reviewed candidates, with compiler acceptance still pending. This note makes no blueprint or manuscript status change.

## Frozen source dependency inventory

The six residual comparison modules need exactly four additional research owners: `NativeContinuationPreglueOrdinaryOffCentreReadout`, `NativeContinuationPreglueOrdinaryOffCentreActual`, `NativeContinuationPreglueOrdinaryReadoutUniform`, and `NativeContinuationPreglueReadoutUniformJets`. All are in `JainFirst.Pairwise`. Their exact sources and direct imports are in the adjacent JSON inventory.

A comment-stripped source traversal against immutable base `823065e09d10b0251c770b0f399ce9424fd15f50`, plus the saved ordinary, residual and geometry source overlays, contains 3,181 implementation dependencies: 3,163 original base modules and 18 explicit added owners. The 18 are six covariance owners, four research bridges, six ordinary-splice owners, one residual-reader owner, and one geometry owner. The traversal has no missing project source. It excludes contribution audits and is not a compiler or binary-cache claim.

Five covariance owners remain byte-identical to `5cbbdccb59a0d003aa8e0c1a0b59acbf56858d95`. The positive-splice owner uses the proof-only revision `e823536c721fadf7e69dc0f439891f0e05f520db`, SHA256 `986abe59ea72c5b2232fe5d807c1497426ffb808f4ca2fd2150dba4ff6e6ed9c`. Its sole change is explicit normalization of the already equal shifted points in five hypotheses. No theorem statement or witness changed, and no compiler diagnostic was reproduced.

## Boundary recovery with the original witness

The existing theorem `exists_mixedStageCompatibleCoreSpatialRecovery_boundary_radius` in [StageRegularity/Readout/ReverseTrace.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/d9f78364c73ef0cad30deb0d00dab165621400d4/JainFirst/Unconditional/StageRegularity/Readout/ReverseTrace.lean) accepts the SAME recovery map Q, original tube C, and global compact recovery, centre-zero and continuity certificates. It produces one positive recovery radius valid on both whole boundary edges. This is the needed geometric input for taking the original physical preglue's boundary values into the original moving trace planes.

The current proof of `exists_originalOrdinary_regionalRecovery` constructs the required canonical Q and certificates but omits some certificates from its returned existential. A later construction must retain those certificates at their original construction and use ReverseTrace before discarding them. An already selected weak Q cannot be retroactively strengthened by independently choosing another Q.

The growing-overlap source checkpoint [b30d101](https://github.com/gexahedron/unit-vector-flows-lean/commit/b30d10143d66139d37ee53b07e0e9b0f11ef7eb5) supplies candidate ambient value and full interior first-derivative bounds on `|s ± R/2| ≤ R/4`, with one rate above the original weight and all bounds chosen before R. Its boundary extension supplies values on both boundary lines by continuity. These value bounds do not alone prove trace-plane transport. After the same-Q reverse recovery step, the existing pointwise tangent-plane theorem can identify the two actual frames' boundary tangent images.

## Preserve the actual residual and full derivative

The covariance identity retains both reader-derivative corrections at the nonzero actual preglue residual. The quantitative source bounds the combined correction by a compact reader constant times `(1 + ||M|| ||N||) ||physicalResidual|| ||jet||`. The actual two narrow-splice wrappers retain the original preglue, the same Q and all coordinate/frame certificates, and choose the common rate and constants before R. Their stated domains are `|s ± R/2| ≤ 1`, not the growing overlap; extending the coordinate/frame comparison to the latter remains necessary.

The existing [StripChartLocalInverse.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/d9f78364c73ef0cad30deb0d00dab165621400d4/JainFirst/Native/StripAnalysis/StripChartLocalInverse.lean) derives raw first-jet inverse identities from differentiable frame fields and their identity on a neighborhood. Combined with genuine growing-overlap frame bounds and the ordinary coefficient drift, it supplies the algebra needed to convert the covariance formula into the actual cut/patch defect estimate. A pointwise inverse alone is insufficient for that derivative identity.

## Preserve the original weight

Ordinary endpoint models should use the existing directional symbols at the two signs of the original δ, as in [Retained/Exterior/Directional.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/d9f78364c73ef0cad30deb0d00dab165621400d4/JainFirst/Unconditional/StageGluing/RightInverse/Retained/Exterior/Directional.lean). A naive translation of the ordinary two-sided weighted symbol leaves a non-small 2δ discrepancy on the corresponding overlap. The directional right-inverse theorem already derives surjectivity from the original completed-section surjectivity, admissible certified ends and Fredholm range argument; it does not require an unsupported small-norm perturbation.

The existing `StripFixedWeightAsymptoticSplice.exists_uniform_fixedWeight_nativeSplice_rightInverse` is the functional-analytic assembly target. It consumes actual finite model inverses, exact boundary-compatible cut/patch maps, uniform full first-jet bounds and the small full-symbol defects. It preserves the original weight and its smooth transition. The original ordinary translation kernel and one physical phase still require their exact kernel/correction attachment and sliced injectivity argument.

## Validation order

The current geometry retry and residual-reader run take precedence. The ordinary-splice workflow draft saved beside this note is deliberately inactive: four fail-closed placeholders require original residual producer terminal outcomes and its literal successfully saved cache key. It retains the standard verified seed fetch and exact branch-local cache admission. Its design review grants no compiler acceptance.

After compiler results, repair only demonstrated or precisely identified source-interface problems, retain original logs and receipts, re-run the exact required fresh roots and audits, and obtain independent mathematical/evidence acceptance before integration. No new mathematical source package or extra cold build is launched by this checkpoint.
