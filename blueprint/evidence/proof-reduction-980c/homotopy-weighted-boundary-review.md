# Independent reduction of the homotopy weighted-boundary assembly

Reviewer: agent `proof_reduction`, 11 December 2026. Baseline active graph: main `bb4df67c3a8c4d4aa726b09c281c45eec1db7e19`. This is a read-only mathematical/source audit. It does not declare any remaining geometric producer formalized.

## Decision

**PASS: retire `continuation-homotopies--weighted-boundary` as one additional Open assembly action**, with all six old direct inputs and their complete prerequisite cones retained. Its conclusion follows on the SAME original compactification from the already accepted discrete-weight extension and boundary-parity theorems, the original same-collar class-addition input, the already retained exact boundary atlas, and finite reindexing on the complete native face types.

The new checked `FiniteWeightedBoundary` module handles the final coefficient regrouping. Its independent generic acceptance is separate, in `finite-weighted-boundary-independent-review.md`. The present review establishes the exact mathematical native assignment and explains why no additional geometric adapter is being hidden in that algebra.

## Original contract and unchanged choices

The original action states: the actual compactified continuation parameter boundary has the weighted composition and identity terms required for the chain homotopy equation. It explicitly includes the two interior end-breaking terms. Fix the original graph, proper stage, selected cylindrical datum A, complete outer chord paths x and y, opposite selected comparison members Kplus and Kminus, original positive weight delta, common coefficient field and characters, and the ONE previously selected relative parameter c*. Use the SAME `H_tau = translatedData Kplus Kminus bplus bminus tau c*`, with the original moving lower track and fixed upper brane.

No endpoint, chord path, datum, K member, correction family, relative parameter, norm, coefficient label or character is reselected. Continuation components are not translated or quotiented. Only the autonomous component is represented by its original translation quotient or its already fixed representative with the existing representative-independent class and weight.

## 1. The original topological space already has the required compact atlas

Let Y be the whole native family of fixed-state-index-zero H solutions with tau >= 0 and the fixed complete outer chords. Let Badd be the finite tagged sum of all composition pairs and all interior end-breaking configurations. Let Z be exactly the original carrier `Y + Badd`, with the SAME metrizable topology required by the still-Open `continuation-homotopies--parameter-convergence-topology` action.

Identity solutions at tau=0 remain inside Y. They are not moved into a newly chosen finite added-face type. The finite added-face set is closed in the retained Hausdorff topology, so Y is open and its inclusion is an open embedding with its original native topology.

The baseline already inlines compactness on this same Z; see `blueprint/evidence/native-proof-simplification-round2-20261210/mathematics.md`, section 6. Native sequences admit a strict subsequence by the original retained extraction, finite/infinite neck alternatives, full level matching, original class and energy conservation, bubble exclusion and low-index classification. The topology producer's exact convergence characterization supplies convergence in Z. A sequence with infinitely many added-tag terms has a constant strict subsequence because Badd is finite. Thus Z is sequentially compact, hence compact by metrizability. This proof assumes neither boundary cancellation nor the final homotopy equation.

The baseline also already inlines the exact boundary atlas; see `blueprint/evidence/further-proof-reduction-7257/homotopy-boundary-atlas-review.md`. Apply pinned TauCeti `exists_chartedSpace_euclideanHalfSpace_one_boundary_eq` directly to Z and its original topology, with designated boundary

`B = {native solutions with tau=0} union {composition tags} union {end-breaking tags}`.

The identity chart is the original relative half-chart. Added-face charts are the original physical recovery collars and their full native-neighborhood coverage. Removing finitely many other added tags makes the image of each collar a neighborhood in Z. Positive-tau unbroken points have the existing actual joint-index-one real charts. The theorem supplies a half-line `ChartedSpace` on exactly Z, with boundary exactly B. It does not create another compactification topology. No smooth atlas or orientation is needed in characteristic two.

All these inputs already belong to the baseline weighted-boundary prerequisite cone. Their original Open statuses remain.

## 2. Complete boundary enumeration and literal four tags

Write I for the whole original chord carrier of A at the outer ends and O for the whole original intermediate chord carrier over the other test curve. The following fibres are complete, with finiteness already retained in the original construction:

- `IdF(i,j)`: all original native index-zero solutions of H_0 with full chords i,j;
- `Inc(i,o)`: all original native index-zero solutions of the right Kminus window;
- `Proj(o,j)`: all original native index-zero solutions of the left Kplus window;
- `D(i,j)`: all original isolated autonomous strips of A, with their original translation classes;
- `H(i,j)`: all pairs (tau,u) with tau>0, u an original H_tau solution of fixed-tau state index -1 with those full chords. Tau is part of this finite native fibre; it is not an extra free real parameter and there is no translation quotient of u.

Native input is the positive end and native output the negative end. The full boundary type is therefore

`IdF(i,j) + (Sigma o, Inc(i,o) × Proj(o,j))`

`+ (Sigma m, H(i,m) × D(m,j)) + (Sigma m, D(i,m) × H(m,j))`,

with fixed distinct tags. This is the exact `HomotopyBoundary` type of the checked generic module, up to its displayed parentheses.

| Geometric boundary point | Exact finite tag | Complete data retained |
| --- | --- | --- |
| Native tau=0 solution | `IdF(i,j)` | Its actual native map, full outer chords, original weight delta and relative coefficient |
| Infinite-neck comparison pair, often stored in left-to-right physical order `(uplus,uminus)` | `Sigma o, Inc(i,o) × Proj(o,j)` via `(o,uminus,uplus)` | The SAME intermediate complete chord o and the two fixed selected K components |
| Autonomous breaking at the native output / negative end | `Sigma m, H(i,m) × D(m,j)` | The actual tau0>0, original H component and original autonomous translation class |
| Autonomous breaking at the native input / positive end | `Sigma m, D(i,m) × H(m,j)` | The same full matching chord and original components, with the opposite end tag |

Map this type into Z by the original native inclusion for IdF and the corresponding tagged inclusion for the other three cases. This map is injective: the native inclusion is injective, the added tags are disjoint, and the original complete component tuples determine their tags. If a geometric presentation stores the autonomous factor first or stores left-to-right comparison order, use the literal product swap and reassociation; retain the same map, class, full matching chord and tau. Existing representative independence handles the permitted autonomous quotient, with no quotient of K or H.

Its image equals the ENTIRE geometric boundary by the exact atlas in section 1. This is not a map to a selected boundary subset. The low-index classification and the original topology/coverage producers exclude all other types before this step; no new classification is inferred from cancellation.

Finiteness uses the complete fixed-K index-zero fibres, the complete positive-tau H index-minus-one fibres, finite original chord carriers and finite original rigid endpoint quotients. The baseline homotopy-count deduction uses actual joint index -1+1=0, isolation, index-minus-one exclusion and unbroken convergence. It does not use this weighted-boundary action or the final homotopy.

## 3. Use exactly the installed original character

On Y assign the original native H continuation weight, evaluated in the original chosen coefficient field. On an added composition tag assign the product of the original Proj and Inc weights. On an end-breaking tag assign the product of the original autonomous and H weights in the corresponding finite-pair order.

The common field may be equipped with its discrete topology for the topological extension theorem. Its ring, elements and character are unchanged; no analytic topology on the field is needed by either generic theorem.

The accepted moving-coefficient readback identifies the installed H/K class with the signed square of the SAME original physical strip in the prescribed common labels. `ContinuationMovingCoefficientLabels/OriginalContract.lean` and its geometry statements retain the original upper support and the common lower coefficient support. Analytic moving branes are not replaced by that larger coefficient support. `CylindricalAutonomousContinuationWeights/Evaluation.lean` and `AutonomousContinuationWeights/Matrix.lean` identify the autonomous continuation view with the original retainedMovingWeight of the entire isolated strip class.

At a composition face the still-Open `capped-weights--continuation-parameter-class-addition` asserts the equality of the original recovered H class with the sum of the two FIXED selected K component classes, on every sufficiently late original raw recovery. It does not merely identify an area or an index. The shared original character and the accepted sewing-weight theorem turn this into

`weight_H(recovery) = weight_Proj(uplus) * weight_Inc(uminus)`.

At an interior end breaking the same unchanged producer supplies the full labelled-class sum of the original H_tau0 component and autonomous endpoint component, on every sufficiently late SAME raw recovery. The autonomous readback identifies the endpoint factor with D's original weight. Thus the product equals exactly `pairWeight wH wD` or `pairWeight wD wH`, respectively. Commutativity permits any harmless physical-order rearrangement, but no coefficient label or character is changed.

The fixed-K coherent class-addition action remains a prerequisite as before, supporting the fixed selected comparison counts and their other uses. The new deduction does not purport to discharge either class-addition construction.

## 4. Continuity of this weight on the same Z

On Y, the original weight is locally constant by the already retained same-coordinate argument in `blueprint/evidence/proof-reduction-920f/homotopy-weight-review.md`. It uses the original radial reference-tube homotopy and the fixed-clock planar gauge homotopy, preserving full ends and coefficient labels. It applies also in the relative topology at tau=0. The original parameter-sections native-coordinate neighborhood and moving-track label attachment remain explicit inputs.

At each added face, take ANY original native sequence converging to that tag. Composition coverage and the exact topology place it eventually on the SAME raw composition recoveries with physical tau arbitrarily large. For an end-breaking face, the original quantitative coverage has the corresponding every-old-physical-neck conclusion: for a bound M, delete the compact finite raw prefix from the covering neighborhood in the SAME Hausdorff topology. The sequence then admits representations with R>M. Exact proper-ray cofinality transfers this statement to the chosen collar parameter when needed. Properness alone is never used as coverage.

Choose M (or the composition tau threshold) beyond the original class-addition threshold. Every sufficiently late sequence term has exactly the face weight defined above. This uses full original labelled-class addition, not energy convergence or a comparison of numerical areas. A common threshold can be increased over the finite face carrier, as already permitted. There is no assumption of equality at every point of an unshrunk original collar.

Now apply the accepted theorem

`NativeCylindricalWeightedBoundary.continuous_of_interior_and_boundary_sequences`

from `JainFirst/Pairwise/NativeCylindricalWeightExtension.lean`, with Y as above, B=Badd, the original topology on Y+B, the open native inclusion, and the original weight. Its hypotheses are precisely: finite added tags, first countability, Hausdorffness, native continuity, and eventual face weight along every original native sequence. All have just been supplied from unchanged inputs.

Identity points need no separate added-face extension. They lie inside Y, where local constancy already includes tau=0. Their actual value is one by the accepted identity count/weight theorem.

## 5. Apply the accepted weighted parity theorem

Use the full injective boundary enumeration of section 2 and the continuous discrete weight of section 4 in

`NativeCylindricalWeightedBoundary.weight_sum_eq_zero`

from `JainFirst/Pairwise/NativeCylindricalWeightBoundaryParity.lean`.

The exact theorem requires a compact Hausdorff half-line manifold, a finite injective enumeration whose image is its ENTIRE boundary, and a continuous discrete weight in a commutative characteristic-two ring. It proves the literal sum over that complete enumeration equals zero. Its proof takes clopen weight fibres of the given manifold and uses boundary parity there; it does not select another compactification, posit a chain map, require square-zero differentials or assume the desired weighted equation.

The accepted native identity declarations `selectedNativeIdentity_fibre_isEmpty_of_ne` and `selectedNativeIdentity_existsUnique_with_weight` in `ContinuationIdentityFace/NativeCount.lean` apply to the SAME original selector, original common weight, complete chords and relative family. The diagonal IdF fibre has exactly one element of weight one and the off-diagonal fibres are empty. The checked new `countMatrix_eq_one_of_identity_fibres` gives the actual identity count.

The exact four-tag sum from parity is therefore the original identity contribution plus the original composition contribution plus the two end-breaking contributions. The new checked `homotopyBoundary_sum` and `homotopy_of_boundary_equiv` perform the complete finite reindexing into the paired count formula. Transpose every operator together only if reading the manuscript's increasing-longitudinal convention; the generic module explicitly proves that operation. The original end-block equivalences and the checked conjugation lemma then handle the separately reviewed displayed triangular-complex coordinates.

## 6. Dependency, circularity and accounting checks

The six original direct inputs are:

- `transverse-test-image--continuation-sewing-weight`;
- `capped-weights--continuation-coherent-class-addition`;
- `continuation-homotopies--identity-face-count`;
- `continuation-homotopies--composition-coverage`;
- `continuation-homotopies--end-breaking-coverage`;
- `cylindrical-comparison--autonomous-continuation-weights`.

All six must be substituted into every surviving consumer, recursively expanding other independently retired wrappers without deleting their remaining inputs. At baseline the sole direct consumer is `continuation-homotopies`. The transitive cone of these six contains 381 existing actions. It contains neither `continuation-homotopies--weighted-boundary` nor `continuation-homotopies`, and has no missing dependency reference.

I explicitly checked that the cone contains the original parameter-convergence topology, parameter sections, moving-track label attachment, parameter Fredholm attachment, unbroken convergence, parameter limit energy and full classes, chain-index law, end-blocks, both coverage constructions and their actual class-addition producer. Baseline retirements already account for parameter regular selection, identity charts, compactness, boundary atlas, weight constancy and parity, with their still-required supplier cones preserved. This review uses those exact existing deductions; it does not revive or silently enlarge a retired contract.

The incremental accounting is **one fewer Open action, no new action, no promotion of an unfinished producer**. The geometric work still Open remains exactly the same work. This wrapper no longer contains independent mathematics: its complete boundary enumeration is the original tagged carrier, its exact weights follow from the original pointwise class-addition producer, and its vanishing sum is the accepted universal parity theorem on the same space. The finite regrouping and endpoint-coordinate algebra now have separately checked source instead of an uncharged handwritten adapter.
