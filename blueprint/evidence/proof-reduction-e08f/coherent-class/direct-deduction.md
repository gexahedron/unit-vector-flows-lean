# Fixed-continuation recovery classes: complete direct deduction

Status: mathematical candidate for independent review. Pinned source: `3539678ad67262604df5af7835d8866d10b3833f`. This report changes no Lean source, accepted compiler receipt, canonical action record, or other worker's implementation. It does not claim a newly compiled all-nine-problem wrapper.

## Proposed reduction and exact scope

Retire the separate Open action `capped-weights--continuation-coherent-class-addition` as the direct deduction below from its **unchanged** original correction family and preglues. Its sole active consumer is `cylindrical-comparison--identify-end-complexes`, which already has all three direct original suppliers (`continuation-maps--breaking-preglue-error`, `continuation-maps--breaking-nonlinear-remainder`, `continuation-maps--breaking-sliced-inverse`). Keep those suppliers, the same correction states and all existing chart, phase, weight, full-chord and member selections. Keep the coefficient-label attachment explicit via the already Formalized `capped-weights--continuation-moving-track-labels`.

Proposed net change: remove one Open action; add zero independent mathematical obligations; promote zero actions to Formalized. This proves the **whole original conclusion**: both ends, all eight fixed compact constructors and the selected moving constructor, every sufficiently late real neck, the full integral signed class, and one threshold for the original finite carriers. It does not merely prove equality after applying a character.

The exact new observation compared with the earlier continuation-index audit is the existing theorem `SquareNeighborhoodRetracts.exists_pos_fixed_end_homotopy_near_compact` in `JainFirst/Unconditional/ContinuationLevelClass/CompactReferenceSquareHomotopy.lean`. It requires only a compact **reference image**, not compactness of the ambient manifold or an additional confinement hypothesis on the comparison map. Use the fixed literal sewn square as that reference. The remaining clock comparison is an explicit application of the already proved, boundary-independent `exists_squareLengthReparam_close_of_two_level_controls`; its original full map inputs are exhibited below. We do not apply the fixed-label exported clock theorem to an ill-typed moving strip.

## 1. Objects and labels stay fixed

Fix one original required problem, its selected member `K`, its retained positive weight, an allowed breaking, and the original chosen chord-flow coordinates at its full matching chord. Write `U_R` for the literal preglue and `T_R` for the supplied frame/tube at neck `R`. Write `x_R` for the state chosen by the one original coherent correction family `C`, and `g_R = T_R.tube.map x_R` for its literal native recovery. No new correction family or source norm is selected.

For a negative breaking, the order from the negative end to the positive end is the autonomous strip `u`, then the continuation strip `w`; the literal sewn square is `B = u.toContinuation.sewMap w`. For a positive breaking it is `B = w.sewMap u.toContinuation`. This notation in the moving case means the existing **coefficient views** of the same original maps, as explained next; the analytic objects themselves remain unchanged.

For all eight compact constructors, the two class labels are the original fixed brane supports. The continuation maps may have full, nonconstant Hamiltonian chords; no step replaces a chord by its corner value. The original boundary embeddings are the existing compact native brane embeddings used by `ContinuationBreakingFrames/PaperCompact.lean` and its `ClassEnds` data. Their images are closed, and `exists_squareNeighborhoodRetracts_of_smoothEmbedding` gives the required retractions. This is the identical geometric input already used in `ContinuationLevelClass/CompactBubbleFreeMatchedClass.lean` and in the two compact preglue readout proofs.

For the selected moving problem, let `Low = movingCoefficientLower ...` and `High = (upperBrane ...).support`. These are **the already installed coefficient labels**, not new analytic boundary conditions. `selectedTrack_subset_movingCoefficientLower` and `physicalProfile_subset_movingCoefficientLower` put every original moving lower track and both autonomous end supports into `Low`. The upper support is exactly `High` throughout. The existing functions `movingStripCoefficientView` and `endpointStripCoefficientView` retain the original map, equation, full chord paths and density definitionally. `retainedK_originalClass` and `installedMovingCoefficientClass_readback` identify their signed-square class with the installed original class, including the original upper-label equality transport and orientation.

The analytic lower track of `g_R` and `U_R` is never changed. The class-comparison homotopy below need only stay inside the **fixed coefficient labels**, which is exactly the original class equivalence relation. It is not asserted to preserve a prescribed moving track at each longitudinal position; reparametrizing longitudinal length would not have that stronger property. The radial part from `U_R` to `g_R` does preserve the original physical track at every point. Neither part supplies a collared geometric Maslov-class comparison; all actual-index and cap-attachment duties remain untouched.

For the moving target, `nonempty_movingCoefficientSquareNeighborhoodRetracts` supplies actual retractions for these exact `Low` and `High`. A supplied original full outer chord gives their nonemptiness. Closedness is `isClosed_movingCoefficientLower` and `cylindricalUpperBrane_support_isClosed`. The target is the same finite product of the complex plane and spheres, hence locally compact. Thus the near-compact theorem applies to these labels without a global compactness premise.

## 2. Every original regional correction has exactly the preglue class

This step needs no small-energy, index, class-conservation, or convergence premise. It holds for every original regional state, not just the chosen zero.

The retained frame has `centre_map : tube.map 0 = U_R`, `full_ends`, and `full_sides`. The already proved `NegativeBreakingFrames.full_boundary` and `PositiveBreakingFrames.full_boundary` in `ContinuationSmoothRecovery/Ends.lean` supply the boundary statement on the **whole compactified square**, including both infinite columns, for every regional state. They use the actual preglue boundary conditions at the two columns, rather than silently extending a finite-source assertion.

For every `r` in the unit interval, the state `r • x_R` remains in the same tube region: the value projection is linear and its sup norm is at most that of `x_R`. `radial_mem_region` proves precisely this. `exists_radial_native_homotopy` proves joint continuity of `(r,q) ↦ T_R.tube.map (r • x_R) q` on the full compactified prism. Its endpoints are the literal `U_R` and `g_R`, and `full_ends` fixes each complete exterior chord at every `r`. The full-boundary theorem keeps every intermediate map on the original physical boundary tracks; their inclusions in the installed class labels give the exact labelled homotopy. Applying `signedSquareClass_eq_of_regional_native_readout` gives `[g_R] = [U_R]`.

This application uses the actual `T_R` supplied to `C`. It does not call an existence theorem to replace it by an independently selected frame. It works separately at every original neck `R` in the correction range, with no neck-dependent loss in a homotopy radius. Existence of the correction, its equation, and native recovery are still supplied by the unchanged producers.

## 3. Complete map comparison of the raw preglue with the literal sewing

We prove, for every tolerance `eps > 0`, that all sufficiently late original preglues admit an end-fixing length map `q_R : [0,1] → [0,1]` such that `sup_(s,t) dist(U_R(q_R(s),t), B(s,t)) < eps`.

This comparison depends only on the two original continuous compactified maps, their complete matching chord, and the original preglue formula. It requires no equation for the sewn map and no change of the preglue.

### The neck displacement estimate, with moving tracks allowed

Let `psi` be the original chord chart and `Phi(t,z) = flow(t, psi^{-1}(z))` its original readout. Its zero is the matching **whole chord**: `Phi(t,0)=x(t)`. Choose a closed coordinate ball contained in `psi.target`. The coordinate model of the actual chord-flow chart is finite dimensional and proper, so its product with `[0,1]` is compact. Continuity of the original flow and inverse chart gives uniform continuity of `Phi` there.

The straightened original maps approach zero at their matching ends, uniformly in transverse time, by `C.tendsto_straight_atTop u.map u.atInput` and `C.tendsto_straight_atBot w.map w.atOutput` for a negative breaking. The positive case exchanges the two components and their ends. The already proved `StripGluing.eventually_commonChart_neck` makes both coordinate inputs arbitrarily small throughout the original splice window. The literal splice is `a_R z_u + b_R z_w`, with both original cutoffs in `[0,1]`; hence its norm is at most `norm(z_u)+norm(z_w)` and tends uniformly to zero. Uniform continuity of `Phi` gives uniform displacement of the splice from the original full matching chord tending to zero.

This is the actual proof of `eventually_negativePreglue_splice_close_chord` and its positive counterpart, with the variable `w` allowed to have its already given moving tracks. Inspecting the proof shows that it reads only `w.map`, `w.atOutput` or `w.atInput`, and the generic `NegativeBreakingPreglueAtLength` or positive record. Those records in `ContinuationBreakingPreglue/Main.lean` already quantify over arbitrary `lower` and `upper` tracks. No fixed-boundary argument is present in the neck estimate, and no coefficient-view substitution changes its chart or preglue formula.

### Negative breaking: all five controls for the existing clock theorem

Use the original compactified path of `u` and that of `w`, meeting at the complete path `x`. The coefficient view is used only to present these paths as fixed-label continuation strips for the sewing notation; both compactified maps are definitionally the originals.

Choose `T >= 1` so that `u(s,t)` is within `eps/2` of `x(t)` for all `s >= T` and `w(s,t)` is within `eps/2` of `x(t)` for all `s <= -T`. These are uniform end limits of two fixed continuous maps on the compactified square; no rate or variation in a family is assumed. Require `R >= 2(T+1)` and the existing preglue threshold.

In `exists_squareLengthReparam_close_of_two_level_controls`, put `l = lengthShift(-R)`, `r = id`, `a = stripParameter(T)`, `b = stripParameter(-T)`, and `c = stripParameter(-R/2)`.

The end conditions are `l(0)=0` and `r(1)=1`. We have `l(a)=stripParameter(T-R) <= c <= r(b)=stripParameter(-T)`, while `a<1` and `b>0`.

On the left retained body, `U_R(l(s),t)=u(s,t)` exactly: this is `beyond_compact` and the original shift law. On the right retained body, `U_R(r(s),t)=w(s,t)` exactly: this is `central_compact`. These equalities include the two infinite columns. On the intervening interval `[l(a),r(b)]`, split at the two original splice boundaries. The outside pieces are matching tails of `u` or `w`, hence within `eps/2` of `x`; the middle piece has the displacement estimate above. The final two required controls are exactly the two chosen matching-tail bounds. Thus **every input** of the existing general clock theorem is supplied, and its end-fixing `q_R` yields the asserted uniform comparison.

### Positive breaking

The order is now `w` then `u`. Choose matching-tail cuts for `w` at positive infinity and `u` at negative infinity. Use `l = id`, `r = lengthShift(R)`, `a = stripParameter(T)`, `b = stripParameter(-T)`, and `c = stripParameter(R/2)`.

Then `l(a)=stripParameter(T) <= c <= r(b)=stripParameter(R-T)`. The left body is exactly `w`; the right body, after `r`, is exactly `u`. The middle interval splits into the two matching tails and the original positive splice window. The same full-chord displacement estimate supplies the middle control. The general clock theorem gives the same conclusion for `B=w.sewMap u.toContinuation`.

No stationary-representative replacement, map translation of the central continuation component, new physical parameter, full-strip equation for the sewn map, or source-weight transport is used. The auxiliary `q_R` is only a comparison homotopy parameter on the compactified source; the actual recovery remains at its original physical neck.

## 4. The moving target adds no confinement or homotopy obligation

For each fixed original breaking, the literal sewn map `B` is continuous on the compact square, so `K_B = range(B)` is compact. It is independent of the neck `R` and of the correction states. Apply the **existing** theorem `exists_pos_fixed_end_homotopy_near_compact` to this `K_B`, the original class labels, and their already supplied retractions. It returns one tolerance `eps_B>0` before the comparison map is chosen.

The theorem's proof explicitly supplies the compact-neighborhood step. Local compactness gives a compact set `K'` with `K_B` in its interior; compactness gives a positive thickening radius contained in that interior; sufficiently close comparison maps therefore land in `K'`; the existing controlled-square retraction theorem supplies the labelled homotopy. Thus no uniform compact image bound for the preglues or corrected strips is a new premise. If desired, the coordinate-ball construction in Section 3 independently gives such a bound for the raw preglues, but it is unnecessary here.

Take `R` beyond the threshold from Section 3 for this fixed `eps_B`. Put `A_R(s,t)=U_R(q_R(s),t)`. Both `B` and `A_R` have their lower and upper sides in the original **class** labels. For `A_R`, this follows from `U_R`'s actual track condition at `q_R(s)` and the already established inclusion of every such track into `Low`. The common full exterior columns agree because `q_R(0)=0`, `q_R(1)=1` and the native full-end identities hold. The donor therefore gives a labelled homotopy between `B` and `A_R` fixing those complete columns. `signedSquareClass_eq_of_fixed_end_homotopy` yields `[A_R]=[B]`.

The exact existing `signedSquareClass_length_reparam` says `[U_R]=[A_R]` for every continuous `q_R` fixing both endpoints; it does not require `q_R` to be a diffeomorphism. Its class labels are fixed, as required. This is why the installed enlarged coefficient label is used for moving problems. No cap or chord is altered.

Finally `sewClass_eq_add` is an integral chain-level identity for the literal concatenated maps, with their full matching path. Hence negative `[U_R]=[u.toContinuation]+[w]`, and positive `[U_R]=[w]+[u.toContinuation]`.

All brackets here are read in the identical original class group. In the moving constructor the already proved original-label equality cast is an identity of labels; applying it to the whole equality preserves addition and yields the installed original classes. There is no inference from scalar weights back to integral classes.

## 5. Original recoveries and the common late threshold

Combine Sections 2 and 4 for the same original `R`, `T_R`, `x_R`, and native recovery. The result is the complete original class-addition conclusion.

For each allowed breaking `b`, the comparison tolerance and neck threshold depend only on its fixed original components, full matching chord and original chord chart. The radial comparison works for every regional correction state, so it imposes no extra dependence on a choice of `x_R`. The original action already quantifies over finite carriers of allowed breakings for the fixed graph and selected problems. Take the maximum of their finitely many thresholds and the original common correction threshold `N`. Empty carriers impose no condition. The result is one `N' >= N` valid for every original face and every real `R >= N'` simultaneously. No uniformity over all unselected Hilbert parameters is claimed or needed; each selected original member is unchanged.

All nine constructors are covered: the eight compact ones use their exact existing fixed labels/retractions, while the selected moving constructor uses the exact coefficient-label attachment and noncompact retractions just exhibited. The base stage and both moving directions are included in those same constructor quantifiers; no separate support or representative is selected.

## 6. Adapter accounting and limits

The remaining Lean implementation consists of a boundary-general version of the already explicit clock calculation, a two-sign application of the already present near-compact labelled-homotopy theorem, and the finite-constructor/finite-maximum wrapper. This report supplies the mathematical proofs of those adapters rather than taking their conclusions as new hypotheses. The clock calculation asks for no new decay estimate, PDE theorem, energy identity, cap calibration, moving-boundary chart, class-conservation theorem, inverse or compactification.

The unfinished construction of the coherent correction family is still supplied by the unchanged nonlinear and sliced-inverse producers. The original signed-class claim is not narrowed to a character, the endpoints are not reduced to corner values, and neither the geometric relative Maslov class nor actual index is inferred from this coefficient equality. Full class conservation for arbitrary degenerating sequences remains a distinct Open action. The strict comparison with the originally selected ordinary-stage end complexes also remains Open.

The owner of the parallel coherent-class implementation should retain that work and may use this derivation to assemble its full wrapper; this candidate does not overwrite that implementation or claim its compiler validation. The proposed graph edit treats this as a now-established direct mathematical deduction, consistent with the previously adopted proof-reduction convention, and makes no status promotion.
