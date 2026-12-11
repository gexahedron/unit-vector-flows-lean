# Second audit of the remaining formalization work

Date: 9 December 2026. This is a source-based workload review, not a blueprint status migration.

## The previous count increase was real

The first proposal did **not** establish a reduction in the number of unproved actions. It removed a demanding general square-zero requirement, but introduced additional coefficient and comparison adapters. Most of the records it retired were already proved. The user's objection to describing 174 → 192 Open records as an established workload reduction is correct.

The immutable proposal is `blueprint-migration.json`, decoded SHA256 `6d88678a356076487018284ae6e3c74be3c66969ea27496ba5c5e696d90cfe90`, public Git blob `3b5dd16f94115ce78d93acb920dffef65ebba77f`. Its baseline is commit `3367d65f2473ad7ed8255f26ec801dfd400715b0`. The same active counts still held at `f8779befa0c7cc301fd3b7066b2db58af613dbd9`.

| Source or calculation | Active records | Proved | Open | Conditional |
| --- | ---: | ---: | ---: | ---: |
| Original proposal baseline | 791 | 607 | 174 | 10 |
| Original unapplied proposal | 783 | 582 | 192 | 9 |
| Main at `14389c1bebb71335e2ad8bbecb51409c475c9fc8` | 791 | 608 | 172 | 11 |

The proposal's arithmetic is `174 − 3 + 21 = 192`. Its 29 retirements consist of 25 Proved records, three Open records and one Conditional record. The three retired Open actions are exactly:

- `ordinary-low-dimensional-compactification--base-index-two-breaking`;
- `pair-square`;
- `pair-square--curved-identity`.

The Conditional retirement is `vertex-zero`, whose original actual-count theorem still assumes the full same-matrix square-zero identity. Removing that record cannot be counted as completing its geometric premise.

Nine of the 21 new actions have implementations in the eight additive reduction modules, and three have pre-existing implementations in `UniversalTrineCoefficients.lean`. Even if all twelve received their required separate acceptance, the numerical result would be **174 → 180**, rather than a reduction. This hypothetical calculation does not grant acceptance or claim that all twelve should have status Proved. Applied to the two subsequent peer status changes, the corresponding calculation is **172 → 178**.

The proposal also narrows 38 originally Open local consumers while broadening 73 originally Open homotopy contracts to cover compact round trips as well as their original moving families. Narrower quantifiers may reduce proof difficulty, but a broader contract is real extra work. None of these scope changes has been counted as a completed action. On current main, one of those 38 local consumers has independently become Proved; the other 37 and all 73 homotopy consumers remain Open.

Sources: [pinned original active graph](https://github.com/gexahedron/unit-vector-flows-lean/blob/f8779befa0c7cc301fd3b7066b2db58af613dbd9/blueprint/milestones.json), [pinned current active graph](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/blueprint/milestones.json), and the complete original records preserved in the proposal.

## Remove the new coefficient detour from the main route

**Retain the original generic-circulation field in the main proof.** The one-variable rational-function field is an optional additional result. It should not be a prerequisite of the simplification.

The original repository already constructs a single nowhere-zero generic graph circulation, proves its conservation and cubic incident relation, and constructs the required field involution at every vertex. The proposed one-diagonal argument works over that original field. There is no need to change the coefficient ring and then formalize a new descent back to the actual counts.

This removes the following nine *new proposal actions* from the main route:

| Proposed action | What is saved by retaining the original field |
| --- | --- |
| `weights--rational-values` | A new record for an optional coefficient construction |
| `weights--rational-characteristic-two` | A new record for already available coefficient algebra |
| `weights--rational-conservation` | A new record for an optional circulation |
| `weights--rational-cubic-sum` | A new record for an optional circulation |
| `vertex-coefficients--universal-domain` | A new graph record for existing localization code |
| `vertex-coefficients--universal-involution` | A new graph record for existing localization code |
| `vertex-coefficients--specialization` | A new graph record for existing specialization code |
| `vertex-coefficients--fraction-field-adapter` | An actual unconstructed adapter to the field-valued native APIs |
| `vertex-count--finite-coefficient-descent` | An actual unconstructed same-carrier coefficient-descent application |

The first seven are principally proof organization, reuse or validation costs. The last two are genuine additional unfinished attachments. Keeping the original field avoids those two attachments without weakening any geometric conclusion.

No graph-endpoint wrapper needs to be written for this decision. The public additive module `RetractedFiniteStageCountEndpoint.lean` already proves `jainFirstConjecture_of_retractedGenericFiniteCountWitnesses` for the original `GenericCirculation.circulation G hb`. The previous rational endpoint and all universal-coefficient sources remain useful preserved alternatives.

Sources: [existing generic circulation and actual vertex involutions](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Pairwise/GenericGraphCirculation.lean), [already implemented reduced generic endpoint](https://github.com/gexahedron/unit-vector-flows-lean/blob/bb021c49785c5666027b1675ad60deb9ff882394/JainFirst/Pairwise/RetractedFiniteStageCountEndpoint.lean), and [domain-valued one-diagonal algebra](https://github.com/gexahedron/unit-vector-flows-lean/blob/bb021c49785c5666027b1675ad60deb9ff882394/JainFirst/Pairwise/OneDiagonalVertexCancellation.lean).

## Finish the native reversal adapter instead of leaving two new actions open

The new additive module `JainFirst/Pairwise/NativeHeightOneDiagonal.lean` supplies the source implementation for the two previously missing adapters:

- `vertex-zero--cross-fibre-reversal`;
- `vertex-zero--one-diagonal-native`, now over the original coefficient field.

It uses the actual `StripAntiSymmetry.isolatedStripHomeomorph` between the entire original isolated native carriers. This sends a strip from `x` to `y` to a strip from the reversed `y` to the reversed `x`. The existing signed labelled-class theorem identifies the class of that actual map. The already proved `exists_nativePolygonWeight_antipode_scalar` then supplies a single endpoint unit on the whole fibre, including an empty fibre. Transporting the finite sum along the same homeomorphism gives the desired relation between the two native coefficient sums.

The matrix theorem keeps `nativeHeightFiniteMatrix` on its original `Bool × Bool` carrier. It derives its support from the existing native parity and free-reversal theorems; it derives the factor-swap relation from the existing same-field symmetry theorem; and it derives the remaining two coefficients from the newly assembled cross-fibre reversal. Thus the public theorem does not ask a caller to provide a separately shaped matrix, an endpoint gauge, a replacement count, a new class evaluation, or a new regularity/index-preservation theorem.

Exactly one entry of the square of the *actual* matrix remains an explicit input. The implementation uses the `(false, false)` label. In the existing native coordinate convention, the Hamiltonian is `−ε · sphereCoordinate 0`, and `endAngle false false = 0`; this label must not silently be identified with the paper's `M+` notation. The manuscript may specify the native chosen chord directly, or use a corresponding label after checking the convention.

`NativeHeightOneDiagonalAudit.lean` checks every declaration originating in the implementation module, including the private matrix lemma and generated declarations, and requires the five public theorem heads to be exported from that exact module. Its allowed recursive axioms are only `propext`, `Classical.choice`, and `Quot.sound`.

At this document's initial preparation, these two new files are **source candidates awaiting fresh compilation and independent original-contract review**. They do not change any active status. Successful adapter validation would remove the two additional adapter obligations; it would not prove the remaining local diagonal boundary identity, select the finite native fibres, or construct the required geometric regularity data.

Pre-existing sources reused directly: [whole isolated-fibre reversal](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Native/StripReversalIsolated.lean), [signed class transport](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Native/StripReversalClass.lean), [original coefficient character](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Pairwise/NativeVertexAntipodalCharacter.lean), [actual finite factor-swap transport](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Pairwise/NativeHeightFiniteSymmetry.lean), and [actual matrix support and complete chord carrier](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Pairwise/NativeHeightFiniteVertex.lean).

## The expensive remaining work is concentrated in continuation homotopies

Counting independent current-main records by their original IDs gives:

| Original unfinished family | Open records | Scope of count |
| --- | ---: | --- |
| Relative homotopy analysis and collars | 81 | `continuation-homotopies--*` and `continuation-analysis--*` currently Open |
| Fixed continuation counts and boundary collars | 30 | `continuation-maps` and `continuation-maps--*` currently Open |
| Disc corrections, recovery and collars | 25 | The explicit disc/pregluing/collar IDs counted below |

These three lists are disjoint. They account for 136 of the current 172 Open records. Counts indicate where the work is concentrated, but do not assign equal effort to every action. In particular, proving one uniform inverse or one complete convergence-topology theorem can be much harder than assembling several finite-count consequences.

The remaining disc list is exactly:

`face-pregluing--disc-slice-inverse`, `face-pregluing--disc-coherent-corrections`, `face-pregluing--disc-coherent-smooth-recovery`, `face-pregluing--disc-corrections`, `uniform-right-inverse`, `collar-coverage--disc-recovery-smoothing`, `collar-coverage--disc-class-addition`, `collar-coverage--disc-total-energy`, `collar-coverage--disc-nonstationarity`, `collar-coverage--disc-recovered-index-two`, `collar-coverage--disc-native-continuity`, `collar-coverage--disc-physical-jets`, `collar-coverage--disc-injectivity`, `collar-coverage--disc-local-fullness`, `collar-coverage--disc-collar`, `collar-coverage--disc-slice-normalization`, `collar-coverage--disc-slice-closeness`, `collar-coverage--disc-value-uniqueness`, `collar-coverage--disc-coverage`, `collar-coverage--collar-coherence`, `collar-coverage--disc-collar-full-convergence`, `collar-coverage--disc-collar-parameter-limit`, `collar-coverage--parameter-full-convergence`, `collar-coverage--disc-collar-sobolev-realization`, `collar-coverage--sobolev-frame-realizations`.

A dependency-closure calculation on the pinned original graph gives 104 Open prerequisites, including itself, below `continuation-homotopies`; 42 below `joint--base-zero`; and 167 below `joint--edge-comparison`. These closure figures overlap and **must not be added**. By comparison, `cross-block-equation` and `canonical-stage-count` have no Open or Conditional records in their current dependency closures. The triangular cross-block identity and finite stage-count infrastructure are therefore real existing producers to reuse now, not new missing geometric tasks.

The next substantive target is to avoid the new compact round trips by a compatible common selection of endpoint data, if that common selection can actually be proved. The precise added actions to eliminate would be:

- `transverse-test-image--compact-retract-data`;
- `transverse-test-image--compact-endpoint-regularity`;
- `transverse-test-image--compact-autonomous-weights`;
- `transverse-test-image--independent-weighted-retract`.

Until the compatible selection and original weight/index attachment are proved, these remain necessary adapters in the independent-data route. The existing compact relative continuation *data* constructors do not prove their counted one-sided homotopies. Merely renaming or bundling the 73 broadened homotopy children cannot count as eliminating that work.

The proposed local stationary-node normalization also remains separate: `local-diagonal--stationary-node-normalization`. Passing to node zero must preserve the actual quotient, labelled class and coefficient. It is not a theorem asserting a uniform bound for arbitrary translations in the original weighted norm.

## Peer progress since the last integration

Only two active node records differ between `f8779bef...` and `14389c1b...`:

| Action | Previous status | Current status | What can now be reused |
| --- | --- | --- | --- |
| `collar-coverage--disc-slice-preglue-closeness` | Open | Proved | Original whole-square preglue closeness for every supplied original reading, including insertion neck and both infinite tails |
| `continuation-maps--breaking-physical-jets` | Open | Conditional | Whole-sequence physical-jet convergence for all nine original continuation constructions, on the same corrections, conditional on exactly its four original predecessors |

The first result does not construct the required reading, normalization, inverse or correction family. The second does not remove its prerequisites `continuation-maps--breaking-coherent-corrections`, `continuation-maps--breaking-smooth-recovery`, `continuation-maps--breaking-physical-equation`, and `continuation-maps--breaking-finite-energy`.

These are peer contributions, not savings credited to the simplification. Sources: [PR 158](https://github.com/gexahedron/unit-vector-flows-lean/pull/158), [PR 157](https://github.com/gexahedron/unit-vector-flows-lean/pull/157), and the pinned active records.

The live original-action lanes also include parameter sections ([claim 170 / PR 173](https://github.com/gexahedron/unit-vector-flows-lean/issues/170)), coherent continuation class addition ([claim 171 / PR 174](https://github.com/gexahedron/unit-vector-flows-lean/issues/171)), cylindrical relative index attachment ([claim 167 / PR 168](https://github.com/gexahedron/unit-vector-flows-lean/issues/167)), native one-dimensional stratum ([claim 159 / PR 160](https://github.com/gexahedron/unit-vector-flows-lean/issues/159)), ordinary compactness selection ([PR 151](https://github.com/gexahedron/unit-vector-flows-lean/pull/151)), and continuation recovered index one ([claim 149](https://github.com/gexahedron/unit-vector-flows-lean/issues/149)). This audit changes none of those owned implementations or statuses.

The convergence-topology obstruction reported in [PR 122](https://github.com/gexahedron/unit-vector-flows-lean/pull/122) is also material: the former relation allowed incompatible rerootings while the building quotient fixed its root. [PR 172](https://github.com/gexahedron/unit-vector-flows-lean/pull/172) supplies a distinguished-output prototype but explicitly leaves the full carrier repair pending. No claim that the remaining boundary topology is a routine wrapper is justified until that repaired relation and its producers are attached.

## Validation state of the earlier eight-module checkpoint

GitHub Actions run `48352296043`, attempt 1, job `148481773777`, is the `pull_request` run for public source head `bb021c49785c5666027b1675ad60deb9ff882394`. At the latest API observation during this audit, its setup, contribution planning and cache restoration steps had succeeded; `Incremental build and scoped fresh checks` was still running. There was no final result and no completed job log from which to name a failing root.

The pull-request head SHA alone is not evidence of the actual checkout merge commit used by Actions. That must be read from the completed log or the source-bound checkpoint before accepting the eight original modules and exhaustive audit. This audit downloaded no multi-gigabyte artifact and asserts no eight-module compiler success.

Source: [the exact workflow run](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48352296043).
