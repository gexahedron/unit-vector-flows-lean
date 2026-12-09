# Author-independent final contract and evidence review

## Decision and scope

**ACCEPTED for the original continuation smooth-recovery implication at proof commit `84a38cf7e411084a7c2b0c036bb61591786d3087`, tree `d7f9b32ca572c818e4e1e064ef5894ead74d3224`.**

Reviewer: agent `/root/independent_referee`, 9 December 2026. I authored none of the nine implementation modules, Audit, contribution manifest, original evidence checker, or earlier authors' source-review reports. I independently inspected their final source types and proof bodies, original frame/preglue interfaces, relevant established analytic primitives, blueprint contract, manuscript passages, and all 22 actual compiled public-type presentations. I authored only this review and the read-only type-presentation helper used to make the large original audit readable.

The acceptance is for `continuation-maps--breaking-smooth-recovery`. Its proper blueprint status is **Conditional on the original coherent-correction producer**. That producer remains a separate obligation: this review does not construct its inverse, phase slice, common constants, coherent zero family, decay, uniqueness or neck continuity. There is no remaining blocker for the reviewed smooth-recovery implication. This decision covers the exact source identified above, not unreviewed future changes.

This final report supersedes the earlier provisional checkpoints. The local executor disconnected during large-audit inspection; the complete original artifact, exact pinned evidence checker and type presentation were subsequently verified on hosted runners. Interrupted local inspections and earlier failed diagnostic builds are not counted as successful evidence.

## Exact original action

The action in [blueprint/milestones.json](../../../blueprint/milestones.json) starts with the coherent continuation correction family C supplied by `continuation-maps--breaking-coherent-corrections`: one choice of common constants and threshold N, and the original inverse and correction state for every allowed breaking and every R ≥ N. For each of those same states, its literal restored map must be smooth on the closed strip, satisfy the original fixed branes or moving tracks, and converge to the complete prescribed chords at the two ends.

The assumptions retain the selected problem, weight δ, preglue, frames, phase and correction family. The original dependency arrows remain:

| Original prerequisite | Reviewed status and role |
| --- | --- |
| `continuation-maps--breaking-coherent-corrections` | Open at the reviewed source; produces the original coherent family. |
| `continuation-analysis--native-local-zeros` | Formalized; its solution-centred charts cannot simply be assumed to cover an off-shell preglue. |
| `continuation-analysis--end-jets` | Formalized; original end analysis remains part of the retained continuation framework. |

No prerequisite is deleted or replaced by an incomplete record. The original correction producer explicitly supplies a common closed ball contained in the original coordinate region, the chosen zero's membership in that ball and slice, the zero equation, and the additional inverse/coherence properties.

## What the actual theorem proves

The source [Interfaces.lean](../../../JainFirst/Unconditional/ContinuationSmoothRecovery/Interfaces.lean) defines `RecoveredMap lower upper input output g` for the supplied compactified map g. Its fields state:

1. Smoothness of the physical map `stripMap g` on `Floer.closedStrip`, including both time boundaries at every finite longitudinal coordinate.
2. Both original boundary tracks at every compactified longitudinal coordinate, including all four corners.
3. Equality of each full compactified end face with its complete original chord path.
4. Uniform convergence in the entire chord-time interval at negative and positive infinity to those same paths.

The smoothness domain is the physical strip ℝ × [0,1]. It is not a claim that the chosen compactification is smooth at infinity. The endpoint assertion is not reduced to one time, one point, or a stationary chord.

`FamilySmoothRecovery T` quantifies every retained neck and every state of the exact source `StripW1p δ (T.frames R hR).planes 4` lying in the full original tube region and solving the original `sectionMap`. The output is the literal `(T.frames R hR).tube.map state`. The frame family is supplied universally; no new family or state is chosen, and no region is reduced.

The actual compiled `paperSmoothRecovery` takes the original `OriginalPacketCylindricalWeight`, original `PaperContinuation`, and **any supplied** `RetainedPaperFrames` for that problem and weight. It concludes `PaperSmoothRecovery` for that same problem and T. Its general version requires only nonnegative δ. The separate `retainedPaperSmoothRecovery` is a specialization to the older retained choice; it does not force a later coherent-family construction to reselect frames.

### Why the generic consumer proves the original same-C statement

Fix the original coherent family C. For a particular allowed breaking, use C's own frame family T, common threshold N and literal state function `state R hR = x_{b,R}`. Its original zero clause and regional clause satisfy `recover_coherent_states`. Alternatively, `recover_coherent_states_of_ball` derives the regional clause from C's original closed-ball inclusion and norm bound.

I inspected both actual compiled consumer types. Their conclusions still contain exactly `state R hR` inside the same tube map at `T.frames R (hN.trans hR)`. The original lower/upper tracks and input/output chords are the same arguments of `RecoveredMap`. The transitivity proof only certifies that the unchanged R lies in the original frame's domain. It does not enlarge N, choose a state or replace a frame.

The inverse, slice, uniqueness, decay and continuity fields remain attached to that unchanged state; elliptic recovery does not need to use them. Applying the theorem to every breaking in the original finite carrier retains the single common N and constants already supplied by C. Universal regional-zero recovery is stronger than this specialization, so no additional selection or uniformity argument is needed.

The consumer's `hRecovery` premise is discharged by the paper theorem for the same T, after selecting the original constructor, family member and negative or positive matched pair. It is not an additional recovery assumption in the original action.

## Analytic argument and absence of circular recovery

### Restored offset to actual weak equation

[Weak.lean](../../../JainFirst/Unconditional/ContinuationSmoothRecovery/Weak.lean) uses the original frame's `section_eq` and `offset_ae`, together with the established `SpatialStripTube.spatialOffsetSection_zero_isWeakCauchyRiemannOn` from [SpatialStripOffsetEquation.lean](../../../JainFirst/Floer/V4/PairExistence/SpatialStripOffsetEquation.lean).

I inspected that existing lemma's statement and proof. It restores the actual centre residual before cancelling the exponential weight. It assumes the original smooth coefficients, background-domain condition, regional state and zero of the offset section. It does not assume that the preglue solves the equation or that the unknown correction is already smooth or native. The new proof handles the opposite summand order by additive commutativity; it never sets the centre offset to zero.

The actual compiled weak theorem has only the original framed data, nonnegative δ, original regional state and original zero equation as its substantive inputs. Its conclusion uses the original principal and negative zeroth coefficients and the same completed coordinate field.

### Interior and boundary regularity

[Interior.lean](../../../JainFirst/Unconditional/ContinuationSmoothRecovery/Interior.lean) derives the weak equation internally and applies `TauCeti.contDiffOn_of_isWeakCauchyRiemannOn` at exponent four. The coefficient background and tube ball are the original ones. The principal coefficient squares to minus identity by its identification with the actual domain-dependent continuation structure and the existing frame-conjugation lemma. The physical result follows by composing the same smooth tube map with the same recovered coordinate field.

The actual compiled conclusion contains both coordinate `ContDiffOn` and physical `ContMDiffOn` on the open strip. There is no premise asserting native membership, physical smoothness or energy.

[Boundary.lean](../../../JainFirst/Unconditional/ContinuationSmoothRecovery/Boundary.lean) derives weak and interior regularity from that same zero before using the established fixed and moving edge bootstraps. I inspected the general signatures in [NativeSelectedContinuationZeroChartsFixedBoundary.lean](../../../JainFirst/Pairwise/NativeSelectedContinuationZeroChartsFixedBoundary.lean): they accept an arbitrary tube/state, the actual coefficient identities on the open strip, weak equation and genuine traces on the prescribed embedding or graph. No native-centre hypothesis is needed.

The moving proof keeps the longitudinal coordinate in the actual lower-track graph and uses the original upper fixed brane, including the upper boundary chart's sign convention. [Moving.lean](../../../JainFirst/Unconditional/ContinuationSmoothRecovery/Moving.lean) supplies the graph geometry from the existing explicit planar-gauge-motion construction. Its smoothness, graph embedding, Lagrangian slices and exact range equality are geometric facts about the prescribed track, independent of the unknown corrected map. Both values of `forward` remain quantified.

### Complete boundaries and end paths

[Ends.lean](../../../JainFirst/Unconditional/ContinuationSmoothRecovery/Ends.lean) proves uniform full-path limits from the same tube's exact end faces and existing strip-parameter convergence. This holds for every state, before using its zero equation.

Finite boundary points use the original `full_sides`. The four corners use `full_ends`, `centre_map` and the original preglue's boundary fields. No closedness of moving tracks is assumed. The actual negative and positive family types use their respective original family projections and unchanged R, hR and b. The actual full-limit type has `output` at `atBot` and `input` at `atTop`, uniformly over the complete `ChordInterval`.

## All nine original constructors

I compared the complete source match against `RetainedPaperFrames` in [ContinuationBreakingFrames/Paper.lean](../../../JainFirst/Unconditional/ContinuationBreakingFrames/Paper.lean), then inspected the actual compiled paper types.

| Original constructor | Original geometry and scope retained |
| --- | --- |
| `ordinary` | Vertex lower and stage upper through `stageNondegenerateEnd`; s is unrestricted and includes the empty stage. |
| `compactPhysical` | Original physical cylindrical supports and datum through `cylNondegenerateEnd`. |
| `compactFinal` | Actual final-time transported lower brane through `finalNondegenerateEnd`; no substituted vertex support. |
| `ordinaryToIncoming` | Original ordinary/incoming coordinates and incoming supports. |
| `incomingToOrdinary` | Original reverse comparison and reversed coordinate order. |
| `selectedCompact` | Both actual selected endpoint data and supplied continuation member; existing end geometry supplies the shared branes. |
| `ordinaryToSelectedIncoming` | The exact selected incoming datum and ordinary/selected coordinate order. |
| `selectedIncomingToOrdinary` | The same selected incoming datum in the original reverse comparison. |
| `selectedMoving` | Original moving lower track, upper brane, buffered window, stage, edge and selected member, for either moving direction. |

Every row quantifies every member of its stored family. Each compact/moving predicate covers both negative and positive breaking and every matched pair. Negative breaking has endpoint strip `Strip Pminus x y` and exterior native ends input and y. Positive breaking has `Strip Pplus y x` and exterior native ends y and output. These are the exact original parent-family indices.

The nondegenerate-end adapter extracts the actual low/high manifold presentations, Lagrangian embeddings and support equalities from the already established end certificate. Its compiled inputs are that original certificate, the same T and nonnegative δ, without an assumption about the unknown map's regularity.

## Manuscript correspondence

I inspected the fixed-boundary and Hamiltonian-continuation passage, and the moving-comparison discussion through the breaking/gluing conclusion, in [s2_flows_bridgeless_graphs.tex](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex). The proof retains the actual domain-dependent equation, original fixed or moving boundary geometry, full parametrized ends and both comparison directions.

There is an established endpoint dictionary:

| Convention | Negative end | Positive end |
| --- | --- | --- |
| Native `Strip input output` and continuation API | output | input |
| Paper arrow x → y | x | y |
| Same physical paper strip in the native API | native output = x | native input = y |

Thus paper x → y is native `Strip y x`, with the same physical map. This contribution introduces no reversal. The existing [NativeCylindricalDiagonalCounts.lean](../../../JainFirst/Pairwise/NativeCylindricalDiagonalCounts.lean) proves the corresponding same-carrier, same-weight transpose identities; [TrineHeightFiniteDifferentialConvention.lean](../../../JainFirst/Pairwise/TrineHeightFiniteDifferentialConvention.lean) and [NativeSelectedStageChainClass.lean](../../../JainFirst/Pairwise/NativeSelectedStageChainClass.lean) provide the matching finite-count and boundary-chain conventions.

**No manuscript mismatch requiring an edit was found within this action.** The smoothness conclusion concerns the physical closed strip; full endpoint continuity and convergence are stated separately.

## Compiler repairs reviewed

All repairs from the initial source to the accepted source were independently compared against immutable preceding Git objects or source-bound failed-run bytes. They were:

- Import-all visibility of the original offset-section definition for its existing rewrite.
- Namespace resolution for original chord-flow coordinates and compact support.
- Equivalent explicit support/nondegeneracy notation and literal type expansions in variable commands.
- Four proposition-valued local declarations changed from `letI` to `have`, with identical propositions and proof terms.
- Qualification of the original moving profile; both exposed profile and clock bodies were inspected and are identical.
- Explicit retention of the already-declared incidence equivalence φ in the selected-moving adapter. The actual compiled type contains that original φ, already present in hQ and passed by the paper theorem; no extra paper assumption is introduced.
- Targeted opening of the exact original `OriginalPacketCylindricalWeight` name. Its definition and the existing nonnegativity projection were checked against the established residual theorem.

No mathematical premise, selected witness, coordinate region, weight, preglue, correction state, map or endpoint was replaced.

## Completed executable-type review

The original Audit directly publicly imports and import-all imports all nine implementation origins, discovers declarations by actual module ownership, includes private/generated declarations, checks required exported kinds and records complete kernel-expression types. I independently streamed its inventory before the local disconnect, then obtained the authenticated hosted presentation of all 22 public heads.

The presentation script is immutable Git blob `afd577cd728e65bac046fc23eb85a4973b27e8e8`, SHA256 `c2bcbe806e0afebfaceee23162611436905489fcfca37a4b1b326448942af9e8`. It asserts the exact original audit digest, streams rows, preserves every outer binder and its kind/type head, resolves bound-variable references, and records raw expression hashes. Repeated inferred structures and leading application arguments are explicitly abbreviated in display; complete original raw types remain in the authenticated artifact. This display helper is not a proof checker.

I directly fetched the presentation job log and inspected all 22 binder lists, substantive type arguments and conclusion relationships against the reviewed source. The following counts are diagnostic outer-binder counts, including typeclass parameters and terminal universal quantifiers; they are not counts of new mathematical assumptions.

| Actual public head | Kind | Outer binders |
| --- | --- | --- |
| `FramedSectionAt.zero_isWeakCauchyRiemannOn` | theorem | 35 |
| `FramedSectionAt.zero_smooth_interior` | theorem | 36 |
| `FramedSectionAt.zero_smooth_closedStrip_fixed` | theorem | 68 |
| `FramedSectionAt.zero_smooth_closedStrip_moving` | theorem | 70 |
| `PositiveBreakingFrames.full_boundary` | theorem | 44 |
| `FramedSectionAt.full_boundary_of_centre` | theorem | 36 |
| `FramedSectionAt.full_chord_limits` | theorem | 32 |
| `NegativeBreakingFrames.full_boundary` | theorem | 44 |
| `compactSmoothRecovery_of_nondegenerateEnd` | theorem | 20 |
| `CompactSmoothRecovery` | definition | 24 |
| `compactSmoothRecovery` | theorem | 56 |
| `MovingSmoothRecovery` | definition | 28 |
| `selectedMovingSmoothRecovery` | theorem | 35 |
| `movingSmoothRecovery_of_geometry` | theorem | 62 |
| `paperSmoothRecovery_of_nonnegative` | theorem | 24 |
| `PaperSmoothRecovery` | definition | 23 |
| `paperSmoothRecovery` | theorem | 24 |
| `retainedPaperSmoothRecovery` | theorem | 23 |
| `FamilySmoothRecovery.recover_coherent_states_of_ball` | theorem | 40 |
| `FamilySmoothRecovery.recover_coherent_states` | theorem | 38 |
| `RecoveredMap` | inductive | 14 |
| `FamilySmoothRecovery` | definition | 30 |


GitHub's upload step reported case-insensitive collisions between the generated per-head names `compactSmoothRecovery`/`CompactSmoothRecovery` and `paperSmoothRecovery`/`PaperSmoothRecovery`. This concerns the auxiliary per-head presentation files, not the original provider, full Audit or exact checker. My review used all 22 complete `TYPE_VIEW_BEGIN`/binder/conclusion/`TYPE_VIEW_END` blocks in the authenticated raw job log. Preserve that complete log or a collision-free combined view alongside the original Audit; a per-head artifact file listing alone is not the coverage evidence.

In particular, the compiled main theorem keeps the original weight/problem/arbitrary T, the selected-moving theorem keeps the original φ and unrestricted direction, the smoothness theorems do not acquire a native/smoothness/energy premise, and both consumers conclude recovery of the literal supplied state at the unchanged threshold and frame.

## Authenticated build and artifact evidence

The proof source is [84a38cf7e411084a7c2b0c036bb61591786d3087](https://github.com/gexahedron/unit-vector-flows-lean/commit/84a38cf7e411084a7c2b0c036bb61591786d3087). I independently queried GitHub run/artifact metadata and the hosted receiver and presentation logs.

| Stage | Exact identity and verified result |
| --- | --- |
| Fresh proof producer | Controller `c427c3fa47fab76cd29325efb37f8cfe42a77939`; [run 48297215790](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48297215790), attempt 1, completed success. Nine implementation roots plus Audit passed fresh checks with unchanged inputs. |
| Original provider ZIP | Artifact `16281736568`, 13,551,956 bytes, SHA256 `5a08fa4a5a38953bae73e58fb1b4ac928fa3fc8927b774d2d6bce2d320ed7890`. I independently rehashed these downloaded bytes and matched GitHub's authenticated size/digest/run/controller metadata. |
| Independent exact receiver | Commit `ae9753b994147de10c8441cf39d59203fea4696a`; [run 48299557233](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48299557233), job `148287895631`, attempt 1, completed success. |
| Receiver artifact | `16282800976`, 24,089,480 bytes, SHA256 `892a874185e9ead216813773c9684318ecc0f2fe12c6e39096a93930c6052414`. |
| Actual-type presentation | Controller `a1e73f930de107628482724bf67bdc8b6dc7b347`; [run 48301182513](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48301182513), job `148293587056`, attempt 1, completed success. The original pinned checker also passed again before the added read-only display step. |
| Presentation artifact | `16283581235`, 24,457,112 bytes, SHA256 `0b2f83cf2b9e2757c37934722dbe33810cead3a38f6708e98033f4ef5fd29b5b`. |

The exact reviewed checker SHA256 is `f000a305bcc6bbf7515aebc696277a882988b83bc65e82b3164831484a3747f2`. The completed hosted checks bind the proof/controller/run/attempt, source hashes and configuration, pinned compiler, all fresh owned outputs, direct owned-import facets and exhaustive actual-origin audit. The compiler SHA256 is `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`.

The authenticated report verifies **10 fresh records, 9 implementation origins, 22 required public heads, 180 originating declarations and 107 private declarations**. The only recursive axioms are **propext, Classical.choice and Quot.sound**. No `sorryAx` or other additional axiom passed.

| Evidence object | SHA256 |
| --- | --- |
| Source binding | `962e6d98eefecfffe4733083273c408296cc0976c46780e3bb8f9ab464fc1b3c` |
| Strict results | `28c7e1b4ea5e8379e18b32dda6db005be612bcf309a92604fcfaaf3dcf17d4ed` |
| Complete original Audit log | `c6787b1de353b365dcff3cf639b14e638f50ed8c708c94319762201af708229a` |
| Original independent checker report | `7457213d0b1406fc77011cf5080170b990101d29ca2c93d3293ac2768076c6e7` |

Before the disconnect, I compared all ten final local Lean sources byte-for-byte with immutable Git objects at the accepted proof commit. The table below records those reviewed source hashes. The linkage from that source identity to compiled outputs is established by the completed exact hosted checker; I do not attribute success to the interrupted local whole-artifact check.

All listed files are under `JainFirst/Unconditional/ContinuationSmoothRecovery/`.

| Source | SHA256 |
| --- | --- |
| `Weak.lean` | `c7d8fe3193e9672f41f26aa78eaba0633976f0b04a9ed6569ee492bde637a7bd` |
| `Interior.lean` | `7287dd24150424cbf44d4758a4a5a4907bee5d21d84aec7f01e06fa9c62e54f1` |
| `Boundary.lean` | `8f4cba7a8d82696b5d8d8e037556d9e6c5a4990f5c3e3618eeaee1f40e1dc0f0` |
| `Ends.lean` | `8e572ab8b8cae6754b758c5e68ea4c772091f648ae6a7eb09a95df2c8f358005` |
| `Interfaces.lean` | `0a39045d0061d40e3a1eb712d28db8bdcc6c62a30fe8a78a2213375ae41aa908` |
| `Compact.lean` | `a69413a47a35f324df132031a0b71313fece374f2f0b0d8969e6466b54239879` |
| `Moving.lean` | `afc47d657f25ec98c8c0551e083e8458a0ea2484420eb7ecdff56a863c51b255` |
| `Paper.lean` | `ebd3af3a2e75cbd09cbdfc0f780eed013b8daa67ccecf9b6b459ccaa91f13377` |
| `Consumer.lean` | `0865e6715b6046eac832c2b7dfae96cc887db9239293e630a11e6e6760cd346b` |
| `Audit.lean` | `ff6155731799a3fe31a49f99b168151d8303aaf0ea133a07607eb9f087230f73` |

## Remaining obligations and permitted bookkeeping

The coherent continuation correction family remains the separate original producer obligation. Pointwise recovery of the physical Floer equation remains `continuation-maps--breaking-physical-equation`; finite continuation energy remains `continuation-maps--breaking-finite-energy`. `RecoveredMap` deliberately contains neither field, and this contribution does not manufacture a native `ContinuationStrip` by assuming them.

Index, jets, native continuity, injectivity, gluing coverage, compactification, finite counts, chain identities and the Jain conjecture as a whole are not certified by this review. Their original statements and owners remain separate.

The reviewed contribution faithfully closes the missing smooth-recovery implication for the original supplied coherent states. It may be integrated and recorded as **Conditional**, retaining the original dependency arrows and producer obligation. No proof module, branch/ref, issue, pull request or blueprint status was edited by this reviewer; only review/display artifacts were created, with immutable blob publication expressly authorized.
