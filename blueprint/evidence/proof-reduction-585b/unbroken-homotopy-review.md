# Unbroken homotopy convergence from the retained extraction

Reviewer/author: dependency-reduction subagent, 11 December 2026.
Baseline: `94a881902930039e96e6d5ed204459e23ccf530f`.

## Decision and scope

Retire the Open action
`continuation-homotopies--parameter-unbroken-convergence` as a deduction
from the unchanged extraction, bubble and full-chord suppliers. This
removes one unfinished action and adds no action. It removes the proposed
separate uniform end-decay theorem: a uniform exponential decay rate is
not needed for the action's actual conclusion, which is uniform value
convergence on the compactified square. All native extraction, parameter
section, class, index and topology constructions keep their honest status.

The original conclusion is retained verbatim: for the one central native
level `(tau_infty,u)`, with finite `tau_infty`, no additional levels and no
bubbles, the SAME extraction subsequence has `tau_n -> tau_infty` and its
original UNSHIFTED maps converge uniformly on the compactified square to
`u`. A subsubsequence is used only inside contradictions; it never replaces
the convergence asserted for the original extraction subsequence.

This is a proof-route deduction. The fixed-datum Lean theorem
`ContinuationChordMatching.eventually_slice_near_chord` cannot be applied
by pretending the varying `H_tau_n` are one datum. Its proof identifies the
precise compactness ingredients; the existing H extraction and equation
passage supply their varying-data versions with no stronger hypotheses.
The whole-tail topological inference is already a genuinely datum-free
Lean theorem, `eventual_neck_closeness_of_signed_chord_readings`.
No new Lean compilation or formalized status is claimed here.

## Exact suppliers and unchanged witnesses

Keep the original graph, proper stage, selected cylindrical height,
complete original chord carriers, selected member `A`, comparison members,
relative direction `c*`, positive weight, compact confinement set, source
maps, parameter sequence, ordered extraction subsequence and its central
map. The central map is at centre zero, without any source translation.

The original five prerequisites remain attached at every surviving
consumer:

- `continuation-homotopies--parameter-ordered-levels`;
- `continuation-homotopies--parameter-level-chord-matching`;
- `continuation-maps--central-level-chord-ends`;
- `continuation-analysis--end-jets`;
- `continuation-analysis--parameter-sections`.

Also name the existing
`continuation-homotopies--parameter-bubble-extraction` and the proved
`cylindrical-test-curves--member-chords-finite` explicitly. Both already
belong to the dependency ancestry of each of the two direct consumers on
the baseline, so this creates no new unfinished supplier and adds no new
transitive ancestor there. Bubble extraction is needed to justify that
absence of bubbles excludes a positive concentration point; filling a
puncture of the limit alone would not give uniform convergence through
that point. The parameter-equation-passage, parameter-confinement,
parameter-small-energy and parameter-data suppliers are already ancestors
through the unchanged ordered extraction.

The complete original node, direct consumers, replacements, source hashes
and material source hypotheses are recorded in
`unbroken-homotopy-source-bindings.json`.

## One common exact exterior at finite parameter

Since `tau_n -> tau_infty < infinity`, there is `B` such that eventually
`0 <= tau_n <= B`. For the literal selected family,
`translatedData_exact_tails` gives the autonomous datum `A` on
`(-infinity,-tau_n]` and `[tau_n+1,infinity)`. The original round-trip clock
is zero on those rays by `clock_negative_tail` and
`clock_positive_tail`; `compactClock_stripParameter` and `lowerTrack`
read the original starting lower brane there, in either prescribed
orientation. The upper brane is the original fixed one. Thus all late
source maps have the SAME complete autonomous endpoint problem outside
`[-B,B+1]`.

This does not replace the varying equation on the middle strip. For any
bad-slice shifts `a_j -> +infinity` or `a_j -> -infinity`, every compact
translated source window eventually lies in this exact exterior. Hence
its equation coefficients, actual boundary slices and their local charts
converge smoothly to the same autonomous endpoint problem. This is the
shifted-data hypothesis already required by parameter-equation-passage.
No uniform-in-neck moving-frame assertion is introduced.

## Unit-scale exhaustion gives small fixed windows

There is one retained centre, zero. The existing ordered-levels contract
explicitly exhausts all remaining unit-scale energy concentrations.
Its stated template `OrderedLevels.LevelsExhaust` means that for every
`eta > 0`, all sufficiently remote radius-two windows have mass below
`eta`, uniformly eventually in the source index. It is not a statement
about the total mass of a neck whose length tends to infinity.

For every fixed compact window `W` and every escaping sequence `a_n`,
cover `W` by finitely many radius-two windows. For a required error divide
it by the finite number of windows and use exhaustion at those finitely
many translated centres. Nonnegative density gives

```
energy(u_n; a_n + W) -> 0.
```

This remains true on every strict reindexing used in a contradiction,
either directly from the uniform form of exhaustion or by the already
proved `tendsto_zero_of_escaping_subsequence`. It neither proves nor
assumes vanishing TOTAL energy on an increasingly long neck. The retained
`parameter-limit-energy` action remains unchanged.

## Every remote slice is near a full endpoint chord

Work in the uniform metric on complete continuous paths in the transverse
chord interval. Fix `epsilon > 0`. If there were no common remote radius
and eventual source index for closeness to the complete endpoint chord
carrier, choose increasing indices `n_j` and bad slices `a_j` with
`|a_j| >= j`, all on one side, staying at least `epsilon` from every
complete chord of that endpoint problem.

Every fixed window around these slices has energy tending to zero. In
particular each point has a disc on which the energy is eventually below
the retained small-energy threshold. Apply the unchanged
parameter-equation-passage action to the original shifted maps with
`Z = empty`. The common exact exterior just established supplies the
limit datum and actual fixed boundary slices. It gives a further locally
smoothly convergent subsequence on the entire closed strip. The limit
lies in the original compact confinement set.

On every compact window, the equation is eventually exactly autonomous
and all chart derivatives converge. Consequently its nonnegative energy
density is the limit density. The vanishing window integrals show that
the limit density is zero (equivalently, use the same local Fatou argument
as the fixed-K near-chord proof). Hence the limit has zero total energy
and is a smooth finite-energy solution of the original autonomous datum
with the original two boundary branes. The existing generic chord-end
completion theorem produces the complete native strip with that same
map. `ContinuationStrip.map_eq_output_of_energy_eq_zero` says that it is
one complete chord at every longitudinal position. Uniform convergence
on the compact transverse segment at zero contradicts the bad-slice
condition; the datum-free
`tendsto_of_tendstoUniformlyOn_segment` makes this last passage in the
continuous-path metric.

We have therefore proved, along the ORIGINAL selected subsequence, for
each `epsilon > 0`, one `R` and one eventual source index such that every
slice with `s <= -R` or `s >= R` is within `epsilon` of some complete chord
of its actual endpoint problem. No arbitrary sequence is promoted to a
whole-sequence limit merely because it has a convergent subsequence.

The varying-data step above is a direct use of the already required H
equation-passage conclusion, not an invocation of the fixed-K exported
near-chord wrapper. It requires no additional convergence, regularity,
frame, energy or decay assumption.

## Pin the full chord on each entire tail

The complete chord carrier is finite by
`retainedData_outgoing_chords_finite` or
`retainedData_incoming_chords_finite`, according to the original starting
curve. The incoming theorem is used only at the retained proper stages.
Apply `exists_pos_separation_of_finite` in the continuous-path metric;
this separates ENTIRE chord paths, not just endpoint values or labels.

Choose the near-chord tolerance less than half that separation. For a
fixed late source index and a negative remote slice, native continuity of
that same compactified strip gives a still farther negative slice close
to the prescribed output chord. Every intervening slice stays near the
finite chord carrier. The continuous slice path cannot switch between
separated chord neighbourhoods: `eq_of_continuous_path_near` pins the
chord at the first slice to that original output chord. The anchor may
depend on the source index and the remote slice; no uniform endpoint rate
is being assumed. The positive tail uses the identical argument toward
the prescribed input chord.

This complete inference is also an exact application of
`ContinuationLevelClass.eventual_neck_closeness_of_signed_chord_readings`
with `N = 0`, sole centre zero, `p n = slice(u_n)`, and the central limit
slice as `lev 0`. Its extra order and interior-neck clauses are vacuous;
its end limits and fixed-slice convergence are already supplied by the
same native strips and central extraction. The output is uniform control
of BOTH whole tails by the ORIGINAL full endpoint chords.

## Finish on the compactified square

No bubbles means no concentration remains on the central level: if a
retained point carried the small-energy threshold, the existing
parameter-bubble-extraction action would produce a nonconstant bubble
on a further restriction of those same source maps. To establish central
uniform convergence for the entire retained extraction, suppose a further
subsequence has bad values on one compact rectangle. Absence of
concentration permits parameter-equation-passage there with `Z = empty`.
Its further local uniform limit agrees with the already fixed central
map off the original finite exceptional set, and hence everywhere by
continuity. This contradicts the bad values. Thus the ORIGINAL central
extraction converges uniformly on each compact central rectangle,
including its boundary. A diagonal small-radius concentration argument
supplies the bubble contradiction if the no-concentration hypothesis
fails on a bad subsubsequence. Removable singularities alone is not used
as a substitute for this argument, and no selected subsequence is changed
in the final conclusion.

The matched-chain action identifies the central level's complete outer
chords with the original prescribed chords. Choose `R` so its own two
tails and, eventually, both entire tails of the approximating maps are
within one third of the requested tolerance of those chords. On
`[-R,R] x [0,1]`, use the central local uniform convergence. On the two
remaining rays use the triangle inequality through the same chord. The
two infinite columns of the compactified square are literally these same
chord paths. This proves uniform convergence on the entire compactified
square. The parameter component `tau_n -> tau_infty` was already part of
the same retained extraction.

## Exact graph edit and count

At each direct consumer replace the removed node by the seven suppliers
listed above. The baseline direct consumers are:

- `continuation-homotopies--parameter-convergence-topology`;
- `continuation-homotopies--end-breaking-preglue-error`.

Retain their original statements and assumptions, adding only an evidence
reference explaining the deduction. Archive the complete retired node
with its original evidence and preserve every original supplier. The
first consumer still has to construct the same metrizable topology and
prove its agreement with the native interior topology. This retirement
does not claim that a level classification already constructs a topology.
The second consumer still has its original quantitative weighted preglue
error task.

On the baseline alone this changes 61 Open + 1 Conditional to
60 Open + 1 Conditional. Combined with the separate common-composition-
coefficient representation it is an additional net decrease of one, not
a double count. The independent ten-row migration is not credited here.
No surviving action is strengthened to include a new independent
conclusion, and no existing unfinished construction is marked Formalized.
