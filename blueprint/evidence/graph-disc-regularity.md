# Original graph-disc full regularity

**Result:** the actual full nonlinear Cauchy–Riemann derivatives are onto Fredholm, with index `dim(L) + 2`, for every point of the complete original native Maslov-two evaluation fibre on the graph vertex brane and every intermediate graph stage. The statements use the fixed round product structure and finite Sobolev exponent `q > 2`.

Exactly two existing blueprint actions are newly proved:

- `round-minimal-disc-charts--remaining-full-operators`.
- `round-minimal-disc-charts--remaining-full-index`.

The original mathematical statements, assumptions, prerequisites and frozen positions are unchanged. The active blueprint still has 557 actions and 1,180 arrows; its statuses change from 418 proved / 135 open / 4 conditional to **420 proved / 133 open / 4 conditional**.

## The theorem now available

For every point in an original native Maslov-two evaluation fibre, the construction chooses a representative with the same full integral relative class, the exact original conformal-quotient point and boundary mark at 1. It constructs an enriched physical nonlinear section on that representative's original completed raw-jet source, with the original boundary support and the literal `Lp` target.

The enriched record retains its finite-radius tube, dense represented smooth core, physical map, frame and residual. Its `hasFDerivAt_zero` field proves that the supplied full operator is the genuine derivative of this same residual. `GraphDiscRegularSection.fderiv_zero` exposes that equality. Fredholmness, surjectivity and the index are proved for this operator.

The final intrinsic statements are:

- [`exists_graphVertexNativeFibreRegularSection_intrinsic`](../../JainFirst/Floer/GraphDiscNativeRegularity.lean).
- [`exists_graphStageNativeFibreRegularSection_intrinsic`](../../JainFirst/Floer/GraphDiscNativeRegularity.lean).

They cover the complete original fibres using the independently constructed `mixedStageDiscMaslov`, rather than a replacement degree invariant or a selected convenient subset of discs. The stage theorem includes the empty stage. At a fully replaced stage, the existing classification makes the Maslov-two branch empty.

**Witness discipline:** select the enriched section once, then use its inherited `GraphDiscSection` for subsequent arguments. The theorem does not prove regularity of an arbitrary earlier, independently chosen existential section. When later work needs the normalization as well, it should choose the stronger sliced record first and project its full section.

## Reduction to the established scalar and active-factor analysis

The new graph-specific work assembles the actual operators from the established scalar, hemisphere and trine calculations. It does not assume a Fredholm certificate for the graph product.

| Factor | Proved full index | Construction |
| --- | ---: | --- |
| Constant trine | 3 | Original tangent range of the trine embedding, adapted coordinates, and scalar real-boundary operators |
| Constant antidiagonal | 2 | Original coupled tangent plane of the antidiagonal embedding and the same scalar reduction |
| Constant equator | 1 | Original scalar real-boundary section and derivative |
| Active trine | 5 | The retained physical trine section and its established derivative |
| Moving hemisphere | 3 | Either original hemisphere, with its original phase and actual scalar derivative |

The constant-factor proof differentiates the variable-coefficient physical residual. At the constant centre, the differentiated coefficient multiplies the zero centre jet, leaving the constant-coefficient operator. Its conjugacy with the scalar model tracks the value and both Cartesian derivative slots of the completed raw source, as well as the actual `Lp` target. The concrete trine and antidiagonal applications derive the adapted-coordinate assumptions from their original totally real embeddings.

Finite-product operators are proved onto and Fredholm, their kernels are identified with products of the actual factor kernels, and their indices add. The nonlinear product section and its derivative use the same completed-source and `Lp` split/join maps. Literal graph-coordinate regrouping then transports the section and derivative together by the original manifold diffeomorphism and continuous linear source/target equivalences.

For the vertex brane, one active trine and the constant trines give `3 * card V + 2`. For every stage, one moving hemisphere, the remaining constant equators and the replaced-edge antidiagonals give `2 * card E + 2`. [`GraphDiscBraneDimensions`](../../JainFirst/Floer/GraphDiscBraneDimensions.lean) proves that `3 * card V` and `2 * card E` are exactly the dimensions of the corresponding original brane model spaces. The final index is therefore the intrinsic `dim(L) + 2` required by the paper.

## Further proved support for the marked problem

The construction also retains a bounded two-dimensional normalization with two genuine source kernel vectors whose slice values are the two standard basis vectors. Restricting the identical physical residual to the resulting source kernel gives an actual derivative that is onto Fredholm with index lower by two. The finite-product, paired-dart and graph-regrouping constructions retain this normalization, and the original vertex/stage consumers yield the expected restricted index `dim(L)`.

[`GraphDiscPiMarkedChart`](../../JainFirst/Floer/GraphDiscPiMarkedChart.lean) constructs an exact homeomorphism of the finite-product completed nonlinear sliced-zero spaces. This is a useful nonlinear zero-set decomposition.

These results do **not** close the native marked endpoint. The final records still need to retain the almost-everywhere physical reparametrization-jet identities through all existential constructions and identify the completed nonlinear zero slice with the original marked conformal quotient. The intrinsic differential of marked evaluation must also be attached to the same sliced kernel.

Accordingly, the marked quotient, sliced-Fredholm, sliced-index, sliced-onto and evaluation-rank blueprint nodes stay **Open**, as do the aggregate endpoint/regrouping and complete Hamiltonian-transported endpoint actions. The algebraic restrictions are supporting results for those precise remaining geometric obligations.

## Correspondence with the paper

The target is §5's **Round disc regularity**, `lem:round-disc-regularity`, in manuscript revision 45. The lemma concerns products of trine Lagrangians, equators and antidiagonals, with the round structure and their appropriately transported Hamiltonian images.

The reviewed full-operator construction and graph applications agree with the paper. No correction to the reviewed statement or its graph applications is indicated, so the manuscript source and PDF are unchanged. This contribution does not yet complete the paper's marked-evaluation assertion, the full constant-kernel/evaluation identification, or every Hamiltonian-image analytic endpoint.

See the [paper correspondence review](graph-disc-regularity/reviews/graph-disc-paper-review.md), [mathematical scope review](graph-disc-regularity/reviews/graph-disc-scope-review.md) and [operator construction review](graph-disc-regularity/reviews/graph-disc-operator-review.md). Their authorship disclosures distinguish independent cross-review from review of the author's own support modules.

## Verification

All **31 additive project sources**—30 implementation modules and one exhaustive audit—passed strict Lean checking with warnings treated as errors.

| Check | Result |
| --- | ---: |
| Actual implementation module origins audited | 30 |
| Distinct originating declarations audited | 569 |
| Private declarations included | 218 |
| Explicit required exported public heads | 102 |
| Additional axioms or `sorryAx` | 0 |
| Current output/import artifact parts checked | 425 |

The audit determines ownership using Lean's actual module indices, includes private auxiliaries, checks each required public declaration in the exported environment, and recursively permits only `propext`, `Classical.choice` and `Quot.sound`. A separate ordinary-import probe confirms accessibility of the principal native-fibre and regular-section APIs.

The [machine-readable integration receipt](graph-disc-regularity.json) binds all current sources to successful checks, logs, direct-import source and artifact hashes, configuration hashes and five output-artifact hashes. Each strict check records the source/configuration/import state before compilation and confirms that it is unchanged afterwards; the integration independently rechecks those current hashes. The [full audit log](graph-disc-regularity/logs/GraphDiscRegularityAudit.strict.txt) and per-module receipts are retained.

Imported ancestors use the existing project and pinned dependency cache. This is not a fresh whole-project or external-library rebuild. The baseline's 7,066 existing project-source/configuration files are unchanged, and the latest upstream fixed-boundary centre-readout addition is preserved. No existing Lean source, other worker's lane, pinned dependency, root umbrella, manuscript byte or frozen layout is modified.

The complete `GenericFiniteCountWitnessConstruction` and the unconditional Jain theorem remain open. The next local target is the physical slice/orbit attachment and original native marked quotient/evaluation construction; the larger compactification, native recovery, gluing and common-data comparison obligations retain their recorded scope.
