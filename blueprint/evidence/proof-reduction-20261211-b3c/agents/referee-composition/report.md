# Independent referee: composition preglue

Verdict: **ESTABLISHED as a direct mathematical consequence**, with the exact adapters below. A net decrease of one Open node is legitimate if these adapters and the unchanged original consumer contracts are retained in reviewable evidence. This review does not certify a new Lean theorem, build, axiom audit, or completed source construction.

Read-only source base: `/Users/n.ulyanov/.codex/worktrees/proof-reduction-20261211-b3c/unit-vector-flows-lean`, supplied commit `5540b7a7`. No compiles, cache operations, canonical source changes, or Git actions were performed. The verdict comes from the original node/consumer contracts and raw Lean definitions/proof bodies, independently of any proposed implementation report.

## Exact original claim

`blueprint/milestones.json:17259` requires, for the SAME retained finite family of composition pairs, one threshold tau0 >= 1 chosen before the pair b, the literal chart cut-and-paste map:

U(b,T)(s,t) = u1(s+T,t) for s <= -1;
U(b,T)(s,t) = u2(s-T,t) for s >= 1;
U(b,T) uses one common-chord chart on -1 < s < 1.

It must be smooth on the closed strip, have the original full outer complete chords, and satisfy the actual H_(T,c*) moving lower track and fixed upper brane. `:17273` retains the exact member A, both selected comparisons, their native strips and full chord paths, the same relative parameter c*, original weight, every proper stage including the empty stage, and the original finite matched-pair carrier. It does not assert that U solves the equation or belongs to the later completed tube source.

## Source facts independently checked

1. `HomotopyEndBreakingPreglue/Main.lean:119` selects `coordinates` from the exact retained datum and supplied full Hamiltonian chord, not either component or a neck. It invokes `movingCollarCoordinates` and retainedData_hamiltonian_zero.
2. `ContinuationBreakingPreglue/ClassesMoving.lean:182` defines that selector by `Classical.choice` of a proved `Nonempty`. Its underlying theorem constructs coordinates from actual lower/upper Lagrangian transversality. Its flow is NOT definitionally known to be identity merely from this selector.
3. `NativeInterface/V2/Ends.lean:50` proves every accepted smooth Hamiltonian flow of a zero Hamiltonian equals identity on [0,1], from its actual ODE and smoothness. Thus `C.hamiltonian_flow.eq_id_of_zero A hH ht q` proves `C.flow t q = q`. Applying this at `q = C.back t x` to `C.flow_back t x` gives `C.back t x = x` on [0,1]. This discharges the existential-choice issue. No zero-H replacement of a nonzero continuation operator occurs; A itself has zero Hamiltonian by `CylindricalAlignedMembers/Readback.lean:46`.
4. `Native/GluingConstantStrip.lean:59` proves every complete Hamiltonian chord of A is constant at its original start point. This retains the full path; it does not replace a chord by an unrelated endpoint.
5. `StripGluingSmooth.lean:66` constructs buffered [-2,2] source/target admission of the affine splice solely from uniform convergence to the common chart center. `:166` then proves smoothness on the entire closed strip, including both seams.
6. `ContinuationBreakingPreglue/Coordinates.lean:251,275` derive the required uniform strip-end convergence from continuity of the native square and its whole constant end face. No exponential decay is needed.
7. `ContinuationBreakingPreglue/Coordinates.lean:462` proves neck-only boundary membership in any set flattened by the common chart. Its proof handles both seam points too and does not assume global fixed boundary conditions on each continuation strip.
8. `NativeCylindricalSelectedComparisonInterfaces.lean:71,81` give the exact negative and positive collars of the prescribed lower track. These clauses cover the compactified endpoints as well as s <= 0 and s >= 1.
9. `NativeRelativeContinuationMovingTracks.lean:226,233,240` prove the literal round-trip lower track is respectively the first comparison track on s <= T, the opposite comparison track on 1-T <= s, and the intermediate end track on [1-T,T]. The definition of this track contains no relative Hilbert parameter.
10. `NativeRelativeContinuationMovingRelative.lean:117` proves exact middle coefficients on [1-T,T] for every c. The original relative parameter alters Hamiltonians through shiftedParameter, not these boundary tracks or the input strip maps. The actual residual mismatch remains and is not discarded.
11. `ContinuationBreakingPreglue/Coordinates.lean:322` defines compactifyStrip; its following start/finish/finite lemmas and continuous_compactifyStrip construct an actual continuous native square from a continuous closed-strip map agreeing with given native squares on both outer tails. `Floer/CompactStripShift.lean:56,60` supply actual compactified shifts and literal finite-coordinate addition. No translation symmetry of continuation solutions is asserted.

## Complete construction and adapters

Fix all original selected objects. Write f for the first comparison direction and !f for the opposite direction. Let Lmid = Track f chordFinish and Lout = Track f chordStart. The exact endpoint clocks give

Track f chordFinish = Track (!f) chordStart,
Track (!f) chordFinish = Track f chordStart.

This is direct by movingBoundaryClock_chordStart/chordFinish (`NativeCylindricalSelectedComparisonGeometry.lean:132,141`) and the definitions of movingProfile/movingLowerTrack, or by the supplied exact collar clauses and a Bool split.

For each original full common chord z, transport only its lower-membership proof across the first equality. Preserve its continuous path, ODE, and both endpoint values. Select C_z by

HomotopyEndBreakingPreglue.coordinates hQ W s p b (!f) Kminus he z.

**Direction correction:** the original coordinates with direction f are at the starting brane of the round trip, whereas the composition neck is at its OTHER brane. Using !f and Kminus, or an explicitly equivalent positive-end chart at direction f, is mandatory. The same choice C_z is retained across every neck and all consumers, and across pairs using that same z.

Let psi_z = C_z.chart. Its center is the original z(chordStart), and center value is zero. Its lower_image flattens Lmid after the exact endpoint-label transport. Its upper_image initially flattens C_z.flow 1 inverse-image of the upper brane; the zero-H flow lemma above rewrites this to the actual same upper brane. This proof is required even though a lower-level constructor uses the identity flow internally.

Write m1,m2 for the native square maps of the two supplied continuation strips, and f1 = stripMap m1, f2 = stripMap m2. The positive face of m1 and negative face of m2 are the same complete chord z. Since z is constant (for actual A), the two convergence lemmas give

f1 -> z(0) uniformly across the closed width as s -> +infinity;
f2 -> z(0) uniformly across the closed width as s -> -infinity.

Their smoothness is a field of the native ContinuationStrip. Apply the two StripGluingSmooth theorems with psi_z and R=T. There is a per-pair bound after which the buffered splice is admitted and the entire closed-strip map

f_(b,T) := StripGluing.chartPreglue psi_z f1 f2 T

is smooth. The function itself is fixed for all T; only its validity ray is restricted. No chart is reselected as T varies.

Increase the per-pair threshold to at least 3. Then [-2,2] is inside [1-T,T]; in particular the actual [-1,1] neck is in the autonomous middle and its translated component coordinates satisfy s+T >= 1 and s-T <= 0. For the lower boundary on that neck, the first strip lies in the positive collar of Kplus and the second in the negative collar of Kminus, which are exactly Lmid. Apply chartPreglue_neck_mem with C_z.lower_image. The actual H lower boundary is Lmid there by lowerTrack_middle. For the upper boundary apply the same neck lemma with the rewritten upper_image and each strip's actual atUpper field.

For s <= -1, chartPreglue_left is exactly f1(s+T,t). Since s <= T, lowerTrack_left identifies the actual H lower track with its original first moving track at s+T, so the first strip's actual atLower proves the boundary. For s >= 1, chartPreglue_right is exactly f2(s-T,t); since 1-T <= s, lowerTrack_right gives its actual second moving track. The upper boundary follows from each original strip's atUpper. This uses neck-only membership, not the inapplicable global fixed-boundary hypothesis of eventually_chartPreglue_boundary.

To supply the native compactification needed by residual and sup-distance consumers, set

a_T = compactStripShift T m1,
b_T = compactStripShift (-T) m2,
U_(b,T) = compactifyStrip f_(b,T) a_T b_T.

Literal left/right formulas and stripMap_compactStripShift give the hypotheses of continuous_compactifyStrip with cuts -1 and 1. Its bundled continuous map has precisely strip map f_(b,T). compactifyStrip_start/finish and lengthShift_start/finish show that both entire original outer chord faces are retained. The lower boundary at the two compactified endpoints follows from lowerTrack_chordStart/chordFinish, the original strip endpoint labels and the exact track endpoint equality; finite lower/upper points were proved above. Thus this is a physical native square, not merely a smooth map with an unproved compactification.

Finally use EXACTLY the originally assumed finite carrier of matched index-zero composition pairs. For each pair obtain its admission bound; take a finite maximum with the old tau0 and 3. For an empty carrier choose max(old tau0,3). This yields a single tau0 before b and after all original selected data. The same argument can take a finite union over proper stages if a common graph-level ray is required; finite stages do not authorize any parameter-uniform bound over arbitrary p,b. No new finiteness hypothesis is introduced, and the already retained original finiteness deduction/suppliers must remain in provenance.

The formula is independent of c*. It satisfies boundary and end laws for ALL c, so specialization to the SAME originally chosen c* is automatic. It remains a preglue of solutions of the original unshifted selected members: the shifted parameters in H_(T,c*) produce the actual window residual, retained by its separate error obligation.

## Consumers and honest graph rewrite

There are exactly three explicit direct `needs` consumers in milestones.json:

* composition-preglue-error (:17281): the same physical H_(T,c*) residual in the original weight-delta L4 target, uniform exponential bound. Keep it Open. The physical U above supplies its center, not this estimate. Keep the actual relativeScale(T)c* residual addition.
* composition-nonlinear-remainder (:17338): same restored F_(b,T), closed source ball, coordinate-region and quadratic remainder estimates. Keep it Open, with its original frames and error prerequisites. A smooth physical U does not construct its completed equation or coordinate region.
* composition-neck-continuous-frames (:17359): uniform-on-entire-closed-strip continuity in T of the SAME U, transport matrices and first jets, with the varying original H data. Keep it Open. Fixed chart selection prevents an artificial discontinuity, but this review does not deduce those quantitative continuity clauses merely from pointwise/joint smoothness.

In each consumer replace only the edge to retired composition-preglue by the exact original preglue prerequisites and/or their same-witness direct-deduction source references, preserving the original derivation of the finite carrier. Add the above literal constructor, selected chart identity, original member/track/full-chord binding, common-threshold proof and native-square adapter to durable evidence. Where the active graph prunes genuinely unused dependencies, retain their original records and provenance outside it; do not smuggle a new finite-carrier premise into a remaining consumer. Other current prerequisites remain unchanged. Preserve all textual references to the retired node by pointing them to the SAME constructed retained U rather than a new existential preglue.

composition-uniform-frames (:17303) remains Open for the restored completed weight-delta W(1,4) sources, actual boundary planes, residual offsets, frames/tubes and uniform jet bounds. composition-coordinates remains Open for reverse weighted membership and tube coverage. These are not requirements of the original physical-preglue node; keeping them Open is faithful to the original split. No conclusion that U is a native solution is made, so constructing a ContinuationStrip (which would incorrectly demand its equation) is neither needed nor justified.

## Circularity and acceptance boundary

The construction consumes exact retained end geometry, comparison track collars, smooth native component maps/full chord faces, and the original finite matched carrier. It does NOT consume the homotopy gluing construction, preglue-error, uniform frames, a completed tube, parameter-section atlas, homotopy compactification, recovery collar, Newton correction, or any result about this same preglue. The given zero-H identity proof concerns A and does not replace H_(T,c*) by zero data. It therefore is not circular.

This proves the full original physical action mathematically under its original supplied objects, including every adapter identified in the request. It supports a net Open decrease of one by retiring this construction into an explicit same-witness direct deduction. It does not support promoting any of its analytic consumers, claiming new kernel checking, or hiding a missing actual finite-carrier supplier behind a general conditional interface.

Independent parallel consumer audit by `/root/referee_composition_preglue/consumer_audit` found no additional contract blocker after reviewing the original full node and all three direct consumers. It independently confirmed the exact quantifiers and that all analytic consumers remain Open.
