# The two H coverage assemblies as direct applications

Source baseline: `3457495a14692575cef443df1410c23c4cba1e09`.
Reviewer: proof_reduction. Candidate actions for independent review:

- `continuation-homotopies--composition-coverage`;
- `continuation-homotopies--end-breaking-coverage`.

Independent review: `external_reuse` accepted both deductions after checking
the original frame, phase, coordinate, small-value uniqueness and topology
contracts. In particular, the phase pullback is required at every original
state and sigma; the inverse-shear argument supplies the original sigma-zero
core without imposing its equation; and the physical residual at the actual
sigma retains its nonzero centre offset. The review also checked the bad-set
sequence contradiction and both exact cofinal-tail directions.
`direct_deductions` independently checked the same nonlinear readback and
the neighbourhood argument, with no substantive missing adapter found.

This review establishes a direct implication of their complete original
quantitative prerequisites. It does not claim that any of those
prerequisites has been proved. Keep their entire original records and
forward every original prerequisite to the surviving consumer
`cylindrical-comparison--identify-end-complexes` if this application is
accepted. The exact H topology and every original extraction, class,
no-loss energy, actual-index, frame, phase, closeness, coordinate,
small-value-uniqueness and continuity task remain.

## 1. Composition: recover the same raw point in every old tail

Fix the original composition pair b and original coherent family. Let
`z_k = (tau_k,w_k)` be any original index-zero native sequence converging to
b in the retained topology. The unchanged `composition-closeness` supplies
`tau_k -> infinity` and

`d_k = dist(w_k.map,U_(b,tau_k)) -> 0`.

From `composition-coordinates`, for all sufficiently large k choose its
state `y_k` in the original coordinate region, with literal map
`T_(b,tau_k)(y_k) = w_k.map` and
`norm(value(y_k)) <= C*d_k`. No Sobolev smallness is inferred from uniform
map closeness. The source membership and trace conditions are precisely
what the still-Open coordinate action owes.

The original restored-section readback identifies
`F_(b,tau_k)(y_k)` with the weighted, framed physical residual of this
native solution. That residual vanishes. Hence it is zero in the same L4
target, including the original centre offset. The uniform small-value
threshold and `d_k -> 0` now allow application of the original
`composition-value-uniqueness`, giving `y_k = x_(b,tau_k)`. Thus

`z_k = (tau_k,g_(b,tau_k))`

for all sufficiently large k. Since the literal homotopy parameter tends
to infinity, this representation is eventually in EVERY prescribed old
physical tail. It introduces no translation of the full strip, change of
homotopy parameter, fresh correction or independent component choice.

## 2. Interior end breaking: retain the actual parameter increment

Fix the original e=(v,w,tau0) and its coherent joint corrections. For a
convergent original native sequence, `end-breaking-slice-closeness` gives
only its physical necks `R_k -> infinity`; its parameter increments remain
the actual `sigma_k = tau_k - tau0 -> 0`. The unchanged
`end-breaking-preglue-closeness` and `end-breaking-coordinates` give states
`y_k` in the original region such that

`T_(e,R_k,sigma_k)(y_k) = w_k.map`

and their continuous values tend to zero in supremum norm. The original
phase pullback is the very same linear functional `lambda_(R_k)` for every
state AND sigma in the region. The chosen native phase is zero, so
`lambda_(R_k)(y_k)=0`.

The full restored physical readback, retaining the nonzero preglue
residual, gives `F_(e,R_k)(y_k,sigma_k)=0`. For large k both its value norm
and `abs(sigma_k)` satisfy the unchanged small-value threshold. Apply the
original joint value-uniqueness theorem. It gives the pair equality

`(y_k,sigma_k) = (x_(e,R_k),sigma_(e,R_k))`.

The recovered native points are consequently the SAME raw curve points
at `R_k`, in EVERY prescribed physical tail. In particular tau is proved
equal to the correction's parameter; it is not adjusted in the
normalization or coordinate step. Both attaching ends use their original
prescribed phase recentering; the continuation component is never
translated.

## 3. Exact reverse-zero readback and its acceptance boundary

The preceding argument does not add a new zero-recognition assumption to
the coordinate actions. Their original frame suppliers already require
that the restored equations read the actual physical residual, including
the original nonzero centre value. Once a represented native map is smooth,
that equality and `Lp.ext` give zero immediately.

For fixed physical tubes the accepted generic theorem is
`ContinuationBreakingZeroReadback.sectionMap_eq_zero_of_native` in
`ContinuationBreakingZeroReadback/Generic.lean`. It applies to any original
`FramedSectionAt K`; its K parameter is arbitrary and its centre need not
solve K. Its proof first obtains smooth-core membership with the actual
inverse reader, then uses `physical_residual_of_restored` and the native
strip's equation. No new end decay or energy estimate appears.

The end-breaking sigma tube has a specifically retained canonical form:
`relativeMovingTube W forward S_R tau0 (tau0+sigma)`, where S_R is the
original sigma-zero framed tube. It is not necessary to pretend there is
an exported `FramedSectionAt` constructor for the whole H family. For its
represented state y, the accepted `relativeMovingTube_map` and
`sectionGaugePhysicalMap_inverse` read S_R.map(y) as the inverse shear of
the original smooth native map. `sectionGaugePhysicalMap_jointSmooth`,
with the source and parameters frozen literally, proves this old tube map
smooth on the closed strip. Apply the accepted
`ContinuationBreakingZeroReadback.mem_core_of_smooth` to the ORIGINAL
sigma-zero `FramedSectionAt`; that theorem needs smoothness, not the
sigma-zero equation. `relativeMovingTube_core` is definitional equality
with this same core. The full physical residual readback explicitly owed
by the original H frame action therefore applies to y at its ACTUAL sigma;
its native equation and `Lp.ext` prove the restored zero.

The theorem `nativeRelativeContinuation_gauge_core_zero_iff_nativeEquation`
in `NativeRelativeContinuationSectionMovingZero.lean` is NOT used: it
assumes a solution at the reference centre, which the preglue is not.
No wrapper claiming a new H residual construction is introduced. The H
uniform-frame and parameter-section producers still owe the entire
original nonlinear residual and joint smoothness at the nonsolution
centre. This deduction uses their stated full readback, not merely the
vanishing completed section at its own centre.

The external source audit additionally located the arbitrary-readout
`moving_coefficients_of_retained_readout`, which has no centre-solution
premise, and `ContinuationBreakingFrames.restoredSection_physical`,
`core_of_native_of_readout`, and `framedSectionAt_of_restored`. These give
an alternative frozen-parameter proof from the same genuine coefficient,
reader and offset inputs. No existence of an unconstructed H section is
inferred merely from those generic heads.

## 4. The original neighbourhood conclusion

Let Z carry the SAME required metrizable topology, I its original native
index-zero subspace, and e the original tagged face. Fix any physical tail
bound M. If no neighbourhood U of e satisfied

`U intersect I subset range(rawCurve on parameters > M)`,

then e would lie in the closure of the bad native points outside that
tail. The standard `mem_closure_iff_seq_limit`, used already in
`Unconditional/Gluing/CoverageTopology.lean`, produces a sequence of bad
points converging to e. The preceding exact reconstruction puts it in
that same tail eventually, a contradiction. Taking the complement of
that bad set's closure gives an open covering neighbourhood. This proves
the action's original local coverage, with EVERY old tail bound. It needs
only the stipulated first countability, not compactness, density, a
boundary atlas or a new compactification.

## 5. Both directions and every new collar tail

The original raw forward convergence is the previously reviewed direct
application in
`further-proof-reduction-7257/homotopy-energy-and-collars-review.md`:
physical jets identify the actual components; the unchanged full class,
actual index, fixed-index bound, exhaustive extraction and
`parameter-limit-energy` supply total energy and the full retained limit.
The end case retains its positive-mass centre-capture argument. This is
not an inference of full convergence from local jets alone. Those entire
producers and the same original full-class attachment remain required.

For composition the original physical parameter tau is already injective
and the collar is the reciprocal parametrization of this raw curve. For
end breaking the retained `generic-topology--proper-ray` gives a ray of
these exact raw points with exact cofinal tail images and the prescribed
physical-neck readback. The ray is not a new family of solutions. A new
collar tail contains an old raw tail, and an old raw tail contains a new
collar tail. Therefore eventual membership in every old physical tail is
equivalent to eventual membership in every new collar tail.

Conversely, raw forward convergence says every neighbourhood of the face
contains one sufficiently late old raw tail. A sequence eventually in
every such tail converges to the face in Z. The original convergence
identity of `parameter-convergence-topology` then gives its full native
strip-level convergence, with total energy, class and parameter clauses.
No continuity of the pointwise physical-neck selector is needed.

This proves the complete every-tail convergence equivalence as well as
the original neighbourhood coverage. No collar image is assumed to be a
boundary neighbourhood before this argument; that is the conclusion.
Neither the topology producer nor any extraction producer is strengthened
or made dependent on coverage. The generic proper-ray theorem and all
original quantitative analytic suppliers remain separately Open.

## Review status

This is a mathematical/source direct-application review. No fresh Lean
wrapper, build or source acceptance is claimed. Independent review must
check the original frozen-equation readback, canonical sigma tube and
all-tail topology statements before these two actions are credited.
