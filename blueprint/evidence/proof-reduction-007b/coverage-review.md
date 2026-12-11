# Surjectivity of the fixed-continuation gluing map

Candidate reviewed against `abfcf8ec177627adf5835a3c8a39489e681c1424`.
This note gives a deduction from existing original contracts. It does not
claim a new Lean acceptance or construct any of the remaining geometric
inputs. The candidate action is
`continuation-maps--breaking-coverage`.

## Objects and hypotheses retained

Fix one of the nine original paper continuation problems, its stored
member, original positive weight, full ordered endpoint paths and boundary
tracks, and one allowed negative or positive breaking. Choose its
autonomous representative once, before the preglue, phase, inverse and
correction family. Every map below uses that representative and the SAME
retained family `T`, physical tube and correction `C`.

Retain all seven original direct prerequisites: recovered index one,
coherent labelled class addition, the proper ray with exact cofinal tails,
escape from unique limits, index-one broken convergence, nearby weighted
coordinates and native zero readback. Their full ancestor closure includes
the original sliced inverse, coherent-correction construction, full-square
preglue comparison, small-value uniqueness, physical jets, energy limit,
phase construction and normalization, and native continuity. Earlier
retirements have replaced some of these named intermediate applications
by their exact suppliers; none is silently assumed proved here.

In particular both complete original conditional premise texts inherited
from the phase-normalization retirement must be copied verbatim to every
surviving consumer. They assert the original native/C1 gauge certificate
and the original supplied sequence readings, not an already normalized
sequence. The original source, nonzero centre residual, chart radius and
full coordinate region are unchanged.

## A fixed representative, not a second choice

`NegativeConverges` and `PositiveConverges` contain an existential
nonstationary autonomous representative. Its quotient point equals the
prescribed boundary point. Equality in the translation quotient means
that it is a constant longitudinal translate of the representative already
chosen for the collar. Use that constant to translate the compact test
sets and adjust every original end centre by the SAME constant. This
preserves escape to the same signed end, all compact-window derivatives,
and the autonomous energy. It changes neither the central continuation
map nor the original sequence. Thus the original convergence predicate
can be read using the collar's fixed representative. No new extraction,
subsequence, equation, perturbation or family choice occurs.

This transport is essential: `OriginalConvergence.lean` deliberately does
not identify separately selected representatives. The direct application
is made only after the actual translation relation has been used.

## Forward direction: each original tail is covered

Let `v_n` converge to the prescribed breaking. With the fixed
representative just explained, apply
`native_negative_phase_normalization` or
`native_positive_phase_normalization`. It returns necks `R_n` tending to
infinity, with `R_n - |a_n|` tending to zero, at which the SAME physical
phase vanishes eventually. The central continuation component is kept
untranslated.

The original full-square comparison
`paperBreakingPreglueCloseness` gives

    d_n = dist(v_n.map, preglue(R_n)) -> 0.

The comparison applies to this normalized neck sequence, to either sign,
and to every supplied original chord-flow chart. Its original energy
convergence premise remains required; no global closeness is inferred
merely from convergence on bounded windows.

Apply `nearby_original_contract` to the SAME `T`. There are original
constants `eta > 0`, `B > 0` and a threshold, independent of `n`, such
that eventually the literal map of `v_n` is the tube map of a state `y_n`
in the original weighted source, region and core, with

    norm(fullBoundedValue(y_n)) <= B * d_n.

The map equality is on the original compactified square. The theorem
does not estimate the weighted Sobolev norm from `d_n`, and the deduction
does not need such an estimate.

`OriginalPhysicalPhaseSlice.whole_region_pullback` reads the already zero
physical phase as the original linear phase of `y_n`. Hence `y_n` is in
the very slice used by the retained inverse and correction. The actual
native zero readback gives `sectionMap(y_n) = 0`, including the generally
NONZERO centre offset of that section.

`paperValueUniqueness` applies to every supplied original
`SuppliedCorrections T`. Let its positive value tolerance be `nu` and its
threshold be `N`. Eventually `B*d_n <= nu` and `R_n >= N`, so

    y_n = C(R_n),  and therefore  v_n = g_b(R_n).

Now fix ANY physical bound `R_1`. Since `R_n -> infinity`, the same
eventual equality has `R_n > R_1`. This proves eventual membership in
EVERY original physical tail, not just one gluing neighbourhood. The
argument uses no inverse derivative of the gluing map and no continuous
choice of the normalized sequence.

## Reverse direction and the cofinal ray

Conversely suppose that for every physical bound `R_1`, the sequence is
eventually represented by `g_b(R)` with `R > R_1`. This implies broken
convergence directly from the real-neck physical-jet and energy limits
of this SAME correction family. Equivalently, choose increasing integer
cutoffs at which tail membership for the first `k` bounds holds and,
between successive cutoffs, choose one representing neck above `k`.
These necks tend to infinity and represent the entire eventual sequence.
The accepted physical-jet theorem gives the central and signed end
readings, and the accepted energy theorem gives exactly the sum of the
two component energies. This recovers the original `NegativeConverges`
or `PositiveConverges`, with the original quotient point.

The proper-ray construction remains OPEN. Its exact tail identities and
cofinal readback transfer the preceding EVERY-old-tail condition to
EVERY-new-ray-tail condition in both directions. The new ray parameter
must not be identified with the old physical neck. Applying
`FaceCollars.eventually_tail_ofGluing_iff` to the new injective ray gives
the collar convergence statement. The already required recovered index
and labelled class inputs keep the ray in the original index-one native
fibre with its original coefficients.

## Why this removes an obligation

The coverage implication now uses only instantiation, the translation
quotient relation, composition of explicit equalities, eventual
inequalities and the existing collar-tail theorem. It requires no new
estimate, compactness theorem, weighted-space construction, physical
inverse or phase-selection theorem. Those constructions remain visible
in the unchanged supplier closure. This is a direct proof-plan
substitution, with its complete original record archived, rather than a
status promotion or a claim that the whole graph theorem is formalized.

## Exact source entry points

| Source | Entry point or field |
|---|---|
| `ContinuationLimitUniqueness/Native.lean` | `NegativeConverges`, `PositiveConverges` |
| `ContinuationPhaseNormalization/Native.lean` | `native_negative_phase_normalization`, `native_positive_phase_normalization` |
| `ContinuationPreglueCloseness/Paper.lean` | `paperBreakingPreglueCloseness` |
| `ContinuationPreglueCloseness/OriginalConvergence.lean` | `negativeConverges_preglue_closeness`, `positiveConverges_preglue_closeness` |
| `ContinuationNearbyCoordinates/Consumer.lean` | `nearby_original_contract` |
| `ContinuationPhysicalPhase/PaperPhaseContract.lean` | `OriginalPhysicalPhaseSlice.whole_region_pullback` |
| `ContinuationBreakingZeroReadback/Paper.lean` | `paperZeroReadback`, `retainedPaperFrames_zeroReadback` |
| `ContinuationBreakingValueUniqueness/Paper.lean` | `paperValueUniqueness` |
| `ContinuationBreakingValueUniqueness/Family.lean` | `SuppliedCorrections`, `ValueUniqueAfter`, `exists_value_uniqueness` |
| `ContinuationJets/Paper.lean` | `paperPhysicalJets` |
| `ContinuationEnergyConvergence/Paper.lean` | `paperEnergyConvergence` |
| `Gluing/CollarGluing.lean` | `FaceCollars.eventually_tail_ofGluing_iff` |

All paths in this table are under `JainFirst/Unconditional/`. Independent
reviews must check the representative transport and complete supplier
bindings before the candidate is used to change the active graph.
