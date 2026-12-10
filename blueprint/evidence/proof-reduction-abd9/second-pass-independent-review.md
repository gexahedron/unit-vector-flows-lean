# Independent review of four further continuation reductions

Reviewed 10 December 2026 against committed first-pass result
ae82658f0ab95d0c5e68f2b638720e9759d4b026, tree
9443b8414394bed789ce8ee05c210161eba2dfc6. This is a separate review:
the first nine retirements and their accepted evidence remain unchanged.
No Lean compiler was invoked and no native construction theorem is promoted.

## Decision and exact accounting

**Accept all four implications below at their existing consumers.**
Each uses the full original conclusion, the same selected data and the
unchanged original prerequisites. An independent substitution simulation
gives 762 -> 758 active actions and 137 -> 133 Open actions, while retaining
615 proved and 10 conditional actions. No action is added. Every surviving
prerequisite closure equals its old closure with these four IDs removed;
there are no missing prerequisites, cycles or unreachable surviving nodes.
None of the four IDs is the target of a conditionalOn producer pointer.
These simulated counts become publication credit only after graph migration.

| Retired ID | Exact original prerequisites to substitute |
| --- | --- |
| continuation-maps--zero-dimensional-compactness | continuation-analysis--endpoint-compactness; continuation-maps--index-zero-single-level; continuation-maps--unbroken-limit-convergence |
| continuation-maps--breaking-native-continuity | continuation-maps--breaking-coherent-corrections; continuation-maps--breaking-equation-continuity; continuation-maps--breaking-smooth-recovery |
| continuation-maps--breaking-collar | continuation-maps--breaking-local-fullness; continuation-maps--breaking-native-continuity; continuation-maps--breaking-carrier-finite |
| continuation-maps--finite-counts | continuation-maps--zero-dimensional-compactness; continuation-analysis--native-local-zeros; continuation-regularity |

Substitute recursively when a prerequisite is itself one of the four.
All remaining statements, assumptions, witness bindings, statuses and
conditional hypotheses must be preserved exactly. In particular, the
actual-index attachment remains an ancestor of the finite-count and collar
consumers; the retirement supplies no independent identification of indices.

## 1. Sequential compactness of the original index-zero fibre

The original target asks that every sequence in the full index-zero native
fibre of the selected K have a subsequence converging to a point in that same
fibre. Fix its original complete chord pair, boundary tracks and weight.
The original fixed-index energy theorem, already an ancestor, supplies a
bound for the entire sequence. The accepted ordered-level extraction
supplies one strict subsequence. The original index-zero-single-level
producer excludes every extra level and concentration point in that same
extraction. The original unbroken-limit-convergence producer then applies
with k = 0: its explicit conclusion is uniform convergence on the full
compactified square to a native K-strip with the same full chords and index.

The remaining topology step is an exact existing specialization.
ContinuationClassLocalConstancy.nativeTopology is induced by the literal
map u.map into C(ChordInterval × ChordInterval, M).
The accepted selected zero-chart homeomorphism uses the same native
subspace of the product of the parameter space and this continuous-map
space. At the fixed selected parameter these are the original fibre
topologies. The pinned Mathlib theorem
ContinuousMap.tendsto_iff_tendstoUniformly applies because the square is
compact. Induced-topology and subtype convergence yield the required native
fibre convergence. Membership of the limit in the index-zero subfibre is
already supplied by the unbroken-limit theorem.

No new index-continuity, endpoint-convergence, no-loss-of-energy or native
topology theorem is required. Those analytic conclusions retain their
original producers. Replace the sole use in continuation-maps--finite-counts
by all three original prerequisites; when finite-counts is also retired,
propagate them to its five consumers listed below.

## 2. Continuity of the same recovered maps

The equation-continuity prerequisite explicitly requires continuity of the
physical tube readout in the native compactified-map topology, in its same
local source trivializations g_a,R. This readout clause is separate from
its C1 continuity assertion for the equation. Consequently no claim about
full-map continuity has to be inferred merely from equation continuity.

For each allowed breaking and each base neck a >= N, coherent-corrections
already requires continuity of the fixed-source states
z_a(R) = g_a,R^{-1}(x_b,R) near a. Compose

    R -> (R, z_a(R)) -> original physical readout at (R, z_a(R)).

The second map is the original readout in that very trivialization.
Its value is definitionally the restored map of the same selected x_b,R.
The retained smooth-recovery conclusion identifies precisely this map as
the native recovery. Generic continuity of products and composition gives
continuity locally at every a; continuous_iff_continuousAt gives continuity
on the full closed ray. At a = N use relative neighbourhoods in that ray.
No extension below N, replacement zero or extra fixed-ball estimate is used.

Both actual continuity statements remain explicit requirements of their
existing producers. The ordinary-stage continuity theorem cited as a
template is not being transferred to a different geometric family.
Substitute the three original prerequisites in breaking-local-fullness
and breaking-collar, recursively when the latter is also retired.

## 3. The original FaceCollars construction

The original target expressly asks for FaceCollars of the native index-one
K fibre and its finite allowed-breaking carrier. Its half-interval extension
is required in this newly formed FaceCollars.Space. Its original assumptions
assign agreement with strip-level convergence to breaking-coverage and
assign global compactness to the separate compactification assembly.

Fix an allowed breaking b. On a sufficiently late open neck ray, the exact
original injectivity prerequisite gives injectivity of the same recovered
map. Native continuity lifts to the original index-one fibre by
continuous_induced_rng and the subtype topology. Membership in that fibre
is supplied by the retained recovered-index-one action.

The local-fullness statement covers every open parameter interval around
every neck in that ray. An arbitrary open parameter set contains such an
interval at each of its points; its image therefore contains a
neighbourhood of each image point. Thus the same map is open.
IsOpenEmbedding.of_continuous_injective_isOpenMap supplies the open embedding.
No image dimension theorem or separate inverse-function argument is needed.

Choose one positive threshold T above the finitely many retained thresholds
and the original correction threshold. The empty carrier permits any
positive T. Restrict the original maps to this later ray.
NativeCoherentBrokenCollar.isOpenEmbedding_restrictRay performs this exact
restriction. Its reciprocalNeckHomeomorph and faceCollarsOfOpenEmbedding
then build FaceCollars with chart value equal to the original recovery at
neck 1/t. The accompanying chart and tail lemmas state the literal readback.

FaceCollars.closedCollar_zero, continuous_closedCollar and
isOpenEmbedding_closedCollar give the requested extension and its own face
point. Their only input here is the FaceCollars record. They assume no
compactness or independent strip-convergence identity. Keep coverage and
energy convergence unchanged. Substitute the original prerequisites at
breaking-coverage and continuation-maps--boundary-gluing.

## 4. Finite counts on the entire selected fibre

The target asks for finiteness of the full index-zero fibre of the selected
K. Its assumptions explicitly retain the native zero-chart topology and
regular isolation; there is no energy cutoff or translation quotient.

Read NativeSelectedContinuationRegularityData.NativeRegularAt at a point
u of that fibre. It retains an actual chart C and represented state x:
the exact section zero, physical-map equality, stateDomain membership,
core membership, actual fixed-parameter fderiv, Fredholm property, its
index equality and its surjectivity. The original actual-index attachment
and original index-zero membership concern this same fixed-state operator.
An arbitrary auxiliary index function or a derivative in a newly selected
chart cannot be substituted.

SpatialStripTube.core_subset_region, region_isOpen and C.section_smooth
give HasFDerivAt for f(y) = C.sectionMap(y,c) at the retained x, where c is
the fixed selected parameter. Fredholmness supplies finite-dimensional
kernel; surjectivity gives range equal to the whole target. The exact
pinned TauCeti theorem not_accPt_levelSet_of_index_eq_zero accepts these
inputs and index zero, and proves isolation in the full zero level set.
Its hypotheses require an ordinary Frechet derivative, with no additional
inverse or neck estimate. The same generic theorem is already used by the
accepted NativeSelectedStageRegularIsolation source; its ordinary phase
slice and translation quotient are not used here.

The retained zeroHomeomorph preserves the parameter and the literal map.
Its restriction at c therefore transfers this isolation to the original
native fibre. One may avoid introducing a separate restriction wrapper:
given native maps converging to u, eventually they lie in C.nativeDomain;
apply the continuous inverse homeomorphism. Its exact readback makes their
parameter coordinates identically c, and their state coordinates converge
to x. Isolation makes these zero states eventually equal to x, so their
maps are eventually equal to u.map. The accepted
ContinuationLimitUniqueness.continuation_eq_of_map_eq then gives equality
of the native strips; the index subtypes add only proof fields.

If the full index-zero fibre were infinite, choose an injective sequence.
The retained full sequential compactness produces a strictly increasing
subsequence converging to a point of that same fibre. The preceding
same-chart argument forces it eventually to equal its limit, contradicting
injectivity. This proves finiteness without a global chart, finite chart
cover, extra topology comparison or additional compactness theorem.

Preserve the three original prerequisites at all five consumers:
continuation-maps; continuation-homotopies--parameter-convergence-topology;
continuation-homotopies--composition-preglue;
continuation-homotopies--composition-uniform-inverse;
continuation-maps--breaking-carrier-finite. Recursively replace the
zero-dimensional-compactness prerequisite by its own original inputs.

## Source identity and review boundary

The following project hashes were independently recomputed. The collar
hash matches both its accepted action review and project-source inventory.
The TauCeti and Mathlib files were read at the exact project pins and
byte-compared with those pinned Git blobs. Their relevant declarations
were also retrieved from the immutable upstream GitHub sources.

| Source | SHA-256 |
| --- | --- |
| NativeCoherentBrokenCollar.lean | 850719616e92e9505f51a92a7cf1b10aeaea8840e56a54ff6fefe292a2caab0f |
| Gluing/CollarAssembly.lean | ccda0621377dfc19fdf7c9329afb6a388d0cd08a84e43ba9cdd5b1d72a304fa9 |
| ContinuationClassLocalConstancy/Topology.lean | d7ffb30303cb86f6a3d23032cf5d06279f88de49b428d63ea45e6ee7c54276ce |
| NativeSelectedContinuationZeroChartsSelectedHomeomorph.lean | c4a3d7b8aac0ec85c9a67e83160cd7e623444a64e86e578e2eaac4e7e4b6d0f8 |
| NativeSelectedContinuationRegularityData.lean | a890351859b165d005e9bb197bccbdf182eb96ca280d88a68dff553f7907d507 |
| NativeSelectedStageRegularIsolation.lean | 2d83795e2909b35c27fa6582d0a00d05b7aab3ba13a866eb7214ca1ab62d94e8 |
| ContinuationLimitUniqueness/Central.lean | 83b20b3b48dfb236a264a9cecc0cf054f10516a3b7d2265546c600980a9dae71 |
| TauCeti Analysis/Fredholm/LevelSet/Basic.lean at aa3cfad1274c06cff25f2b58848498b3c3f68d0f | 7f1cb73182b96228414ff34ba0462bab79d607adb9a8a870f187a6211d24a187 |
| Mathlib Topology/UniformSpace/CompactConvergence.lean at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 | ec55afc2d484341c059a74c1e5d5f2c64aad39dec968e255772268cd3ed601e7 |

Companion reports continuation-second-pass-review.md and
topology-second-pass-review.md record the individual original-contract
and historical-acceptance checks. This independent review accepts direct
applications of existing general theorems and elementary subtype/readout
steps. All hard same-data producers retain their full original scope.
The separate varying-H collar targets, which refer to a previously
specified H convergence topology, receive no reduction credit here.
