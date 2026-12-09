# Continuation smooth recovery: original contract and manuscript review

**Review date:** 9 December 2026.  
**Action:** `continuation-maps--breaking-smooth-recovery`.  
**Coordination claim:** [issue #141](https://github.com/gexahedron/unit-vector-flows-lean/issues/141).  
**Published complete-source checkpoint:** [`a10491ba7a0c594155ee676af93989f41661d49b`](https://github.com/gexahedron/unit-vector-flows-lean/commit/a10491ba7a0c594155ee676af93989f41661d49b), covering the reviewed additive `ContinuationSmoothRecovery` implementation.  
**Verification state:** mathematical/source review; compilation and the exhaustive recursive-axiom audit are pending. This document does not certify kernel acceptance.

## Reviewer scope and independence

The reviewer is the `paper_gap_audit` subagent in session `bfe99ba5fb3e`. I authored `Weak.lean`, `Interior.lean` and `Compact.lean`. The discussion of those three files is an author review. I independently inspected the source supplied by the other agents in `Boundary.lean`, `Ends.lean`, `Interfaces.lean`, `Moving.lean`, `Paper.lean` and `Consumer.lean`, and compared it with the original frame interfaces, the relevant existing analytic theorems, the blueprint contract and the manuscript. This is not a claim that the complete contribution has an independent author-free review. The separate compiler and audit work belongs to the build reviewer.

All implementation files named below are under `JainFirst/Unconditional/ContinuationSmoothRecovery/`, unless a different path is written explicitly. Only this action is being reviewed. The review does not certify other agents' correction, inverse, compactification, disc, or count constructions.

## The exact original action

The original statement in [`blueprint/milestones.json`](../../../blueprint/milestones.json) reads:

> Let C be the coherent continuation correction family of continuation-maps--breaking-coherent-corrections: one choice, made once, of common constants, a neck threshold N and, for every allowed breaking b of the finite carrier and every R ≥ N, of the right inverse with range in the one-phase slice and a zero x_{b,R} of the retained restored completed continuation equation of the preglue of b at R, with the correction clause; g_{b,R} is the literal restored map of x_{b,R}. For every allowed breaking b and every R ≥ N, the map g_{b,R} is smooth on the closed strip, satisfies the boundary conditions of K (branes or moving tracks) and has the full chords x and y as its limits at s = +∞ and s = −∞.

Its original assumptions are:

> Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase.

The original dependency list is unchanged:

| Original dependency | Blueprint status at review | Role in the contract |
| --- | --- | --- |
| `continuation-maps--breaking-coherent-corrections` | Open | Produces the one common choice of inverse, slice, constants, threshold and zero states. |
| `continuation-analysis--native-local-zeros` | Formalized (`proved`) | Existing native zero-chart analysis; charts centred at actual continuation strips are not by themselves a recovery proof at a preglue. |
| `continuation-analysis--end-jets` | Formalized (`proved`) | Existing analysis of the original ends used by the retained continuation framework. |

The previous evidence correctly identified the missing point: a preglue need not be a continuation solution, whereas native-zero charts are centred at actual solutions. The new proof addresses the restored equation at that original off-shell preglue. It does not infer a native chart from the existence of the sought corrected strip.

At this review checkpoint the action remains Open because verification is pending. After acceptance, the proper bookkeeping is Conditional on the unchanged original coherent-correction producer. This review supplies no justification for marking that producer Formalized or deleting any prerequisite arrow.

## What is actually proved

`RecoveredMap lower upper input output g` contains exactly four geometric conclusions for the supplied compactified map `g`:

1. `stripMap g` is smooth on `Floer.closedStrip`, namely the physical strip `ℝ × [0,1]`, including its lower and upper sides at every finite longitudinal coordinate.
2. Its complete compactified lower and upper faces lie in the prescribed tracks, including all four corners.
3. Its negative compactified face is the entire `output` path and its positive compactified face is the entire `input` path.
4. As the physical longitudinal coordinate tends to either infinity, the maps converge uniformly in the whole chord-time interval to those same paths.

Smoothness at finite longitudinal points and continuity at the compactified infinite faces are distinct assertions. The proof does not silently strengthen physical-strip smoothness to smoothness of the compactification at infinity. Conversely, it does not weaken the end assertion to a single time, a point, or a stationary chord.

`FamilySmoothRecovery T` quantifies every `R ≥ T.start` and every state of the exact source `StripW1p δ (T.frames R hR).planes 4` that lies in that frame's complete region and is a zero of that frame's `sectionMap`. Its conclusion names the literal map `(T.frames R hR).tube.map state`. The family `T`, its per-neck selection and the state are all inputs.

`CompactSmoothRecovery T` and `MovingSmoothRecovery T` quantify every negative and positive matched pair in the supplied retained records. `PaperSmoothRecovery ... problem T` then quantifies every member of the stored continuation family for each of the nine original `PaperContinuation` constructors. The closed `paperSmoothRecovery` theorem requires only the original `OriginalPacketCylindricalWeight`, the original problem and any supplied `RetainedPaperFrames` of that problem. Its more general nonnegative-weight form needs `0 ≤ δ`; the original weight already supplies this inequality.

## Why universal-zero recovery proves the same coherent-family conclusion

Fix the coherent correction family `C` of the original producer without replacing any of its data. For an allowed breaking `b`, let `T` be its retained frame family, let `N` be `C`'s common threshold, and take `state R hR` to be precisely `C`'s chosen `x_{b,R}`. The producer's correction clause places this state in the original closed ball, and that original closed ball is contained in the original tube region. Its zero clause is the equation `(T.frames R ...).sectionMap (state R hR) = 0`.

The universal theorem therefore applies directly to these chosen states. `Consumer.lean` implements this restriction in two forms:

- `FamilySmoothRecovery.recover_coherent_states` consumes the original state function, original threshold and its regional-zero clauses.
- `FamilySmoothRecovery.recover_coherent_states_of_ball` consumes the original closed-ball inclusion, the original norm bound and the same zero clause, and derives the regional clause.

Both conclusions contain exactly the given `state R hR` inside the given tube map. Neither theorem chooses a state or family. The `hN.trans hR` proof only witnesses that the same `R ≥ N` lies in `T`'s original domain; it does not enlarge `N` or change the frame's fields. The extra inverse, one-phase slice, uniqueness, decay and continuity fields carried by `C` are not needed for this implication and remain untouched.

Applying this argument to each `b` in the finite carrier retains the single common `N`, radius and other constants already chosen by `C`. The universal theorem is stronger than the finite-carrier specialization, so no additional selection or uniformity argument is required for smooth recovery. The contribution intentionally does not define an incomplete replacement for the full coherent-correction producer and call it `C`; it consumes only the producer's already specified clauses that are mathematically needed here.

## The source theorem chain

| Step | Source and public theorem | Mathematical content checked |
| --- | --- | --- |
| Original restored section to weak equation | `Weak.lean`, `FramedSectionAt.zero_isWeakCauchyRiemannOn` | Uses `section_eq` and `offset_ae` of the same frame and the established `SpatialStripTube.spatialOffsetSection_zero_isWeakCauchyRiemannOn`. The nonzero centre residual is retained. |
| Interior elliptic regularity | `Interior.lean`, `FramedSectionAt.zero_smooth_interior` | Applies `TauCeti.contDiffOn_of_isWeakCauchyRiemannOn` at exponent 4, with the same smooth coefficient background, then reads the same physical tube map. |
| Actual almost-complex structure | Existing `Pairwise/NativeSelectedContinuationZeroChartsInterior.lean`, `SpatialStripTube.continuationPrincipalInFrame_mul_self` | The principal coefficient squares to minus the identity because it is the actual continuation structure at the actual domain point, conjugated by the tube frame. The datum remains longitudinally dependent. |
| Fixed boundary regularity | `Boundary.lean`, `FramedSectionAt.zero_smooth_closedStrip_fixed` | Uses existing fixed-Lagrangian boundary bootstrap with the actual weak equation and the same physical side traces. No native centre is required. |
| Moving boundary regularity | `Boundary.lean`, `FramedSectionAt.zero_smooth_closedStrip_moving` | Uses the existing lower-track graph and upper fixed-brane bootstrap. The graph clock is the original physical longitudinal coordinate. |
| Original full boundary | `Ends.lean`, `FramedSectionAt.full_boundary_of_centre`, `NegativeBreakingFrames.full_boundary`, `PositiveBreakingFrames.full_boundary` | Finite side points come from the retained tube. The four corners come from the original preglue and unchanged end faces; no closedness of a track is assumed. |
| Original full chord limits | `Ends.lean`, `FramedSectionAt.full_chord_limits` | Uses the exact compactified end identities and the existing uniform strip-parameter limit theorems. This holds for every state, before using its zero equation. |
| All retained compact pairs | `Compact.lean`, `compactSmoothRecovery`, `compactSmoothRecovery_of_nondegenerateEnd` | Applies the preceding conclusions to both signs of every supplied matched pair; fixed-boundary geometry is supplied by the existing nondegenerate end presentation. |
| All retained moving pairs | `Moving.lean`, `movingSmoothRecovery_of_geometry`, `selectedMovingSmoothRecovery` | Supplies the exact selected moving lower graph and original upper embedding, for either value of `forward`. |
| All nine original problems | `Paper.lean`, `paperSmoothRecovery_of_nonnegative`, `paperSmoothRecovery` | Exhaustive constructor match against `RetainedPaperFrames`, with the original problem parameters and original weight. |
| Same coherent states | `Consumer.lean`, the two `recover_coherent_states` theorems | Restricts universal recovery to the already supplied state function and threshold without choosing replacements. |

The weak step is the essential difference from simply reusing a theorem about an actual solution centre. The frame states `sectionMap b = spatialSection b + offset`, while the existing offset API writes `offset + spatialSection b`. The proof uses commutativity of addition and `section_eq` to identify these expressions. It then uses the actual almost-everywhere formula for `offset`; it never sets that offset to zero.

The interior argument restricts the smooth original coefficient background to the open strip, proves that all evaluated fibre coordinates remain in the original tube ball, and applies the established elliptic theorem. The `principal_native` identification is used only where it is supplied, on the open strip. The boundary argument uses the established graph bootstrap, which accepts that interior coefficient identification together with the closed-strip weak equation and actual traces. It does not invent an extension of `principal_native` to the boundary.

## Nine-constructor coverage

The following table compares `PaperSmoothRecovery` and `paperSmoothRecovery_of_nonnegative` against the original `RetainedPaperFrames` definition in `ContinuationBreakingFrames/Paper.lean`.

| Original constructor | Original boundary geometry retained | Concrete geometry supplier |
| --- | --- | --- |
| `ordinary Pm Pp s Kf` | Original vertex lower brane and `nativeStageBrane s`; includes `s = ∅`. | `stageNondegenerateEnd G φ Pm s rfl`. |
| `compactPhysical i Kf` | Original vertex lower brane and the physical cylindrical upper brane at `i`. | `cylNondegenerateEnd` at `Physical i`, using `paperEnd hQ i`. |
| `compactFinal i Kf` | The actual final-time Hamiltonian image of the lower brane, with the same cylindrical upper brane. | `finalNondegenerateEnd` at `Physical i`, using `paperEnd hQ i`. |
| `ordinaryToIncoming P s Kf` | Original vertex lower brane and the original incoming cylindrical support at `(s,false)`, with the given ordinary/incoming coordinates. | `cylNondegenerateEnd` at `Physical (s,false)`. |
| `incomingToOrdinary P s Kf` | The same original supports and the given incoming/ordinary coordinates in the opposite continuation comparison. | The same physical incoming end presentation. |
| `selectedCompact pm pp i Kf` | Original vertex and cylindrical upper branes; the two actual selected data remain `Q.data pm i` and `Q.data pp i`. | `cylNondegenerateEnd` at `Q.data pm i`, with its existing end proof. Only the shared boundary geometry is used. |
| `ordinaryToSelectedIncoming P s p Kf` | Original incoming supports and the actual selected incoming datum `Q.data p (s,false)`. | `cylNondegenerateEnd` at that same selected datum. |
| `selectedIncomingToOrdinary P s p Kf` | The same supports and selected incoming datum, in the reverse comparison. | The same selected incoming end presentation. |
| `selectedMoving s he p b forward Kf` | Original moving lower track, original upper brane, original buffered window and exact direction `forward`; actual `Kf.family.data c` remains unchanged. | `selectedMovingSmoothRecovery G φ edge (Physical (∅,false)) WB forward s`, using `physicalLowerContinuationTrack_hasGeometry` and `upperBrane_isLagrangian`. |

Every row quantifies every member of its stored family and both breaking signs. For negative breaking, the continuation component has endpoints `input` and the matching chord `x`, the attached strip is `Strip Pm x y`, and the restored map has original exterior endpoints `input` and `y`. For positive breaking, the continuation component has endpoints `x` and `output`, the attached strip is `Strip Pp y x`, and the restored map has exterior endpoints `y` and `output`. These are exactly the parent `NegativeBreakingFrames` and `PositiveBreakingFrames` indices.

The `NondegenerateEnd` adapter extracts the actual low/high boundaryless manifold instances, Lagrangian embeddings and support equalities stored in the already proved end presentation. It does not assume regularity or nondegeneracy of an unknown corrected map. In this application the stronger nondegenerate-pair field is used only to obtain the prescribed Lagrangian geometry.

## Parameters and witnesses preserved

The inspected theorem types preserve the following items literally:

- The selected `PaperContinuation`, graph and incidence data, ordinary axes, trine family and Hilbert parameter, selected end-family members, test window, buffer, edge, stage and direction.
- The continuation datum `K`, including its actual longitudinal dependence and actual Hamiltonian and almost-complex structure. No zero-Hamiltonian or autonomous replacement is introduced.
- The original complete chord paths, matching chord, attached strip and continuation component. No evaluation at a single chord time replaces a path.
- The original preglue, coordinate family and supplied retained frames. `paperSmoothRecovery` accepts any appropriate `T`; the separate `retainedPaperSmoothRecovery` merely specializes to the already published choice and does not impose that choice on consumers.
- The original weight `δ`, original growing `StripW1p` source and original `StripLp 4` target. Nonnegativity is deduced from the original weight, without choosing a new one.
- The original `s = 0` weight centre, frame radius, coefficient domain, background and nonzero offset. The coefficient restriction follows the stored equality of tube radius and fixed coefficient radius.
- Every original tube region and every original retained neck length. No smaller ball, later threshold, restricted state class or native/core membership is introduced.
- The literal correction state and tube readout. The consumers do not change the supplied phase, inverse, common constants, uniqueness or continuity witnesses.

## Endpoint convention and manuscript correspondence

The relevant manuscript source is [`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex), especially the fixed-boundary-structure paragraph, the displayed Hamiltonian continuation equation and ordinary continuation discussion around lines 759–810, and the moving-continuation breaking/gluing conclusion around lines 1422–1435 at the reviewed source snapshot. The equation uses the actual domain-dependent structure and Hamiltonian. The contribution retains that dependence and the actual fixed or moving boundary geometry.

There is an established endpoint naming dictionary that must be stated when comparing Lean with the paper:

| Description | Negative end, `s → -∞` | Positive end, `s → +∞` |
| --- | --- | --- |
| Native `Strip input output` / `ContinuationStrip ... input output` | `output` | `input` |
| Manuscript arrow `x → y` | `x` | `y` |
| The same physical manuscript strip in the native API | Native `output = x` | Native `input = y` |

Thus paper `x → y` means native `Strip y x`, with the same physical map. `RecoveredMap` follows the native order, just as the original blueprint action does. It proves uniform convergence to `output` at `atBot` and to `input` at `atTop`. This is not a reversal of the strip or an exchange of the two physical ends.

This convention is already resolved by primary repository sources. `Floer/StripCore.lean` and `Floer/ContinuationCore.lean` give the actual endpoint identities. `Pairwise/NativeCylindricalDiagonalCounts.lean` explicitly explains the paper/native row convention and proves `increasingIsolatedMatrix_eq_transpose` and `stageIncreasingMatrix_eq_transpose` using the same isolated-strip carrier and unchanged weights. `Pairwise/TrineHeightFiniteDifferentialConvention.lean` gives the corresponding actual finite trine-count transpose. `Pairwise/NativeSelectedStageChainClass.lean` proves that the native strip boundary is the full `input` chord chain minus the full `output` chord chain, which becomes the paper's `e_y - e_x` under this dictionary. The current action does not evaluate a matrix or modify an oriented class.

The manuscript invokes ordinary continuation and breaking/gluing as part of the chain-map and inverse-homotopy argument. This contribution formalizes one analytic prerequisite of that argument: a zero of the original completed off-shell preglue section recovers a smooth map with the original boundary and end data. It does not claim that this prerequisite alone proves the continuation chain-map theorem. With the established endpoint dictionary, no unresolved manuscript mismatch or required manuscript edit was found within this scope.

## Separate remaining obligations

The coherent correction family has not been constructed by this contribution. Its common constants, inverse in the one-phase slice, unique zero, decay and neck continuity remain the original producer action. The theorem here is an implication for the same supplied zeros.

The pointwise physical Floer equation remains `continuation-maps--breaking-physical-equation`. Although the weak equation is proved as an intermediate analytic input, `RecoveredMap` intentionally has no pointwise-equation field. Finite continuation energy remains `continuation-maps--breaking-finite-energy`, and `RecoveredMap` has no energy or integrability field. In particular, the contribution does not manufacture a `ContinuationStrip` by assuming those missing fields.

Index, physical jets, native continuity, injectivity, gluing coverage, compactification, finite counts, chain identities, and the Jain conjecture as a whole are not consequences claimed by this action. Their original statements and owners remain separate.

## Verification gates still to complete

No `sorry` or new axiom declaration was found in the inspected implementation sources. That source observation does not substitute for Lean checking or recursive axiom collection. The fresh source-exact builds of every owned root, the exhaustive actual-origin audit including private/generated declarations and public types, and the audit's permitted recursive axioms (`propext`, `Classical.choice`, `Quot.sound`) must pass before acceptance. Build results, exact accepted source hash and published evidence must be recorded separately; they were pending when this review was written.
