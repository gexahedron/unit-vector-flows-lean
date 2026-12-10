# Continuation phase normalization: manuscript and original-contract review

Reviewer: `paper_audit`, 10 December 2026.

**Source-contract result: pass, with an explicit eventual-index clarification.**
Fresh strict compilation and independent review of the exact compiler-exported
types and definition bodies remain pending. This document does not grant
blueprint or executable-evidence acceptance.

## Scope and separation of authorship

The reviewer independently examined `Domain.lean`,
`ReferenceDerivative.lean`, `ReferenceIntegral.lean`, and `Native.lean`.
Those files were authored by the parent agent and `claims_audit`.
The reviewer authored `Core.lean`, `SequenceRoots.lean`, and
`PhaseReturn.lean`; their independent mathematical review is recorded by
`claims_audit` in [upstream-reference-review.md](upstream-reference-review.md).
The discussion of these three files below explains the mathematical route and
does not substitute for their author-separated review.

This review covers the original action
`continuation-maps--breaking-phase-normalization`, whose unmodified record is
saved in [original-contract.json](original-contract.json). Its two original
prerequisites remain:

- `continuation-maps--breaking-phase-slice`;
- `continuation-maps--index-one-broken-convergence`.

## Manuscript contract

The reviewed manuscript is
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, starting from main
commit `57f24704ded209067fedc2274e8fd002353759b1`.

The fixed-boundary structures and continuation discussion in Section 3
(around lines 759–811, including `eq:fixed-boundary-structures`) retain the
selected continuation problem. The fixed-index energy paragraph (around
lines 874–881) says that continuation maps count index-zero strips and their
chain-map identities use index-one strips. The moving-boundary comparison
(around lines 1422–1434) then uses compactness up to breaking and gluing to
obtain the continuation identities.

The phase construction following `lem:isolated-forward-slice` (around
lines 2883–2905) fixes a nonstationary autonomous strip, its tubular chart and a
smooth compactly supported covector normalized on its longitudinal derivative.
Its phase is read through the inverse of that same tubular chart. The
positive translation `u(s+t,τ)` has phase derivative one at zero. These are
the precise local mathematical data used by the new derivative and return
proofs.

The manuscript also discusses a unique, continuously selected phase-zero
shift on a neighbourhood. The present contribution proves the weaker
sequence-level fact needed by this action directly: along the supplied
convergent sequence, some phase-zero shifts tend to zero. This uses
continuity, the derivative at the limiting strip, the intermediate value
theorem, and selection of a zero with minimum absolute value on a fixed
compact interval. Neither continuous selection nor uniqueness is assumed
or asserted by the native consumers. No manuscript edit is required for this
deduction.

## Exact retained phase fields

The comparison source is the immutable PR #143 mathematical candidate
`22ae26adfe77c13985f3ca9af270aec517201d19`, with selected-equation integration
candidate `e781f88e356706c1aa09a6e30b2601e0ef811de2`. Main commit
`66fd24c6e772ed443a11acc99ccca074eee4425a` has now merged the primary phase
construction through PR #219. Its phase-slice action is Conditional on the
original equation-continuity prerequisite. The selected-equation integration
remains a separate reference and is not included in that primary main payload.
The earlier branch checkpoint
`25f9fa2018f6d182d0d38b7d9b98f9e15faa54ae` must not identify the later candidate.

The main `ReferencePhase.lean` blob is
`ff6991a991a512a87ba6aa12d525920748017118`; the main
`PaperPhaseContract.lean` blob is `00d1e51b4b3bcd13ef13c659b38b5eb24e459581`.
Both are byte-identical to the reviewed immutable mathematical candidate.
Consequently this merge changes no field interpretation or hypothesis below.
This document reviews that source identity and application contract; the
upstream contribution's executable acceptance is recorded by its own receipt.

For `D : OriginalReferencePhase u S a0`, the correspondence is:

| New explicit argument | Original supplied field or theorem |
| --- | --- |
| `β` | `D.test.cutoff` |
| `ℓ` | `D.test.covector` |
| Smoothness, compact support, interior support | The same `D.test` fields |
| `C` | `D.chart` |
| `hSource` | `D.chart_source` |
| `hGraph` | `D.chart_graph`, after expanding `augmentedTube S` |
| `hCentre` on `tsupport β` | `fun z hz => D.centre_tube (D.test_support hz)` |
| `hNorm` | `D.normalized` verbatim |
| Original offset `a0` | The same parameter of `D` |

The new `referenceDomain` expands the original
`physicalPhaseDomain D.test D.chart a0`. The new `referencePhase` expands
the original `physicalPhase D.test D.chart a0` at identity fibre alignment.
Both measure restrictions are retained: volume is first restricted to the
open strip and then to the original cutoff support. The phase is not replaced
by another observation, frame, normalization, tube or autonomous
representative.

The centre equality is already a theorem of `OriginalReferencePhase`, not a
new geometric assumption. The original tube supplies its positive radius and
the law identifying its inverse frame with its actual vertical derivative.

## Independent review of the four geometric modules

### Domain

`referenceDomain_isOpen` applies the tube lemma over the original compact
cutoff support. `referencePhase_continuousOn` integrates a continuous family
of bounded observations on that compact support. Its domain remains the
domain of the supplied augmented inverse chart. No global inverse chart or
uniform control on the complete compactified square is assumed.

`physicalProfile_tendsto_of_compact_windows` converts the original compact
closed-strip readings into compact-open convergence on physical maps.
For an arbitrary compact subset of the plane it uses the continuous
projection `(s,t) ↦ (s,chordParameter t)`. Its image is a compact subset of
the closed strip, and `stripMap` already factors through this transverse
projection. The longitudinal coordinate is unchanged. This reduction is
valid for the exact existing `CompactReading`; it does not strengthen the
convergence premise to uniform convergence on the compactified square.

### ReferenceDerivative

`reference_frame_zero` identifies the retained frame at zero with the
original tube's zero fibre frame.
`reference_inverse_fibre_hasMFDerivAt` differentiates the identity obtained
from the supplied augmented chart and its inverse, and uses the original
`tube_frame_symm` law to identify the inverse vertical derivative.

`reference_inverse_shift_hasDerivAt` keeps the chart's physical source
coordinate `z - (a0,0)` fixed while shifting only the target value
`stripMap u.map (z + (t,0))`. The derivative is consequently the original
frame applied to the original longitudinal tangent. The same cutoff and
covector are applied in `reference_phase_integrand_hasDerivAt`.
This is the positive-shift derivative, with sign plus one after normalization.

### ReferenceIntegral

`reference_phase_centre` proves domain membership and phase zero at the
original strip using the exact chart inverse law and centre equality.

`reference_phase_hasDerivAt` obtains one common small translation
neighbourhood from compact support and open domain, differentiates the actual
compactly supported integral, and substitutes the pointwise derivative from
`ReferenceDerivative`. The original normalization integral is exactly its
derivative. Passing between the double restricted phase measure and volume
on the support is justified by `tsupport β ⊆ openStrip`; passing from the
support integral to the full normalization integral is justified by the
cutoff vanishing off its support. The derivative-one premise is proved from
the original raw fields, not accepted as a new input.

### Native

`exists_reference_small_returns` produces small phase returns from the
preceding domain, continuity, centre and derivative theorems. Its inputs are
the literal original phase fields and convergence of the supplied sequence.

`exists_reference_negative_necks` and
`exists_reference_positive_necks` use the original `CompactReading` and the
corresponding divergent centre sequence.

`native_negative_phase_normalization` and
`native_positive_phase_normalization` consume actual continuation strips
with the same datum, tracks, full endpoints and limiting autonomous strip.
They use only the value component of the supplied `SmoothReading`, so the
original smooth broken convergence supplies enough information. They return
the central `SmoothReading` at centre zero literally. No central map or
source sequence is translated, and no new subsequence is taken.

The result is universal in the original finite-dimensional target manifold
and supplied tube/phase data. Each of the nine original paper continuation
branches supplies an `OriginalReferencePhase` of this same type. Therefore
the field instantiation above applies to ordinary, compact and moving cases
and both directions without selecting new geometric data. The local argument
does not use index one; its stronger generality includes the action's
index-one sequences.

The compiled target is this universal native theorem. The correspondence to
the nine original constructors is the literal field comparison above; this
contribution does not claim a separately compiled constructor eliminator or
an additional compiled adapter importing `OriginalReferencePhase`.

## Signs and the unchanged limiting component

The physical translation convention is
`physicalTranslate(q,m)(z) = m(z - (q,0))`.
Original convergence at centres `a_n` reads `v_n(z + (a_n,0))`, so its
physical shift is `-a_n`. For the constructed return shifts `q_n → 0`:

| Breaking | New neck | Exact normalized readback | Eventual neck error |
| --- | --- | --- | --- |
| Negative, `a_n → -∞` | `R_n = q_n - a_n` | `v_n(s-R_n,t)` | `R_n - |a_n| = q_n` |
| Positive, `a_n → +∞` | `R_n = a_n - q_n` | `v_n(s+R_n,t)` | `R_n - |a_n| = -q_n` |

Both neck sequences tend to positive infinity and are eventually positive.
Their error tends to zero, the exact retained phase vanishes on the end
readback, and the compact-open limiting autonomous map is still the same
`u`. No phase or component replacement is hidden in the sign conversion.

## Required statement clarification

The original action did not explicitly qualify its phase-zero assertion by
“for all sufficiently large n”. The formal theorem necessarily does:
membership in the local phase domain and phase zero hold on a tail.
Convergence and a local phase construction do not constrain an arbitrary
finite prefix.

This is an explicit clarification, not an all-index result. The manuscript's
local neighbourhood argument already has this meaning, so no change to the
manuscript is needed. The inactive evidence draft records the clarification.
Any published action statement should carry the eventual quantifier.

## Acceptance boundary and executable review

This contribution is intended to make phase normalization conditional only
on the two original geometric inputs listed above. It does not construct
the phase slice or extract an index-one broken limit.

It also does not prove a continuous or unique selector for all nearby maps,
phase zero at arbitrary early indices, all adjusted-centre smooth jets,
whole-strip preglue closeness, weighted coordinate membership or norm
smallness, collar coverage, the continuation compactification, or the full
Jain conjecture.

The generic three modules and the three geometric helpers (`Domain`,
`ReferenceDerivative`, and `ReferenceIntegral`) have warning-clean incremental
compiler passes. `Native` remains unvalidated: one candidate failed on model
inference in theorem statements, and the next failed on chart-variable references
in proof bodies. The current explicit-binder repair has received source-contract
review and awaits fresh compilation. No successful final exhaustive audit has
been recovered. Final acceptance requires fresh checks of all seven implementation
roots and both audit roots, the exhaustive actual-origin/axiom audit, and independent
review of the complete compiler-exported types and contract definition bodies
against the final source hashes. Those final checks are **pending**.

## Source candidates and compiler-directed repairs

The following exact geometric source candidates have received this independent
source-contract review. These hashes do not assert successful strict compilation
or acceptance of the final exported compiler records.

| Source under `JainFirst/Unconditional/ContinuationPhaseNormalization/` | SHA256 |
| --- | --- |
| `Domain.lean` | `2d520d7a521e34e3c3b7c5ea4ca9224aeb593a05c8dd844c9264de9381a3b007` |
| `ReferenceDerivative.lean` | `39679f5a5a0bb344c01f2d45d8ed9b1179439b12f0545d5c10692f4fd8651af6` |
| `ReferenceIntegral.lean` | `3af3724ec4e1c027ad45e129fbd36c2d2c0ca90cf424928eb6b65df6f877f90b` |
| `Native.lean` | `6426896c363cc9e0f0369b8c3c47f058b0cebab5aa84128ae5332319c0a378ea` |

The derivative repair makes the ordinary `E → E` chain-rule derivatives and
their equality explicit. Its local Hausdorff instance is inferred from the
existing normed data. Changing `letI` to the compiler-suggested `let` removes a
style warning; neither edit adds a theorem assumption.

The integral repair unfolds the same open- and closed-strip membership
predicates, simplifies application of the zero function, updates a deprecated
lemma name, and annotates the compact-support integrability statement to fix
its intended volume measure. The phase's two restrictions, its normalization
integral, all supplied geometric data, and every theorem hypothesis and
conclusion are unchanged. Both repairs pass the independent mathematical
contract review; their complete compiled-type review remains pending.

The subsequent integral-tail repair invokes the already established original
integrand derivative directly and evaluates its continuous-linear-map equality
at one. Its final integral comparison is pointwise congruence using the exact
physical readback identity, after the same measure-restriction simplification.
This changes only proof elaboration: the derivative, phase, normalization,
original offset, hypotheses and conclusions remain identical. The updated
integral hash above records this independently reviewed candidate.

The native elaboration repair supplies the already retained model explicitly
as `(I := I)` to `referenceDomain`, `referencePhase`, and their openness and
continuity theorems. This is the same model carried by the supplied tube,
inverse chart, autonomous strip and continuation datum. It introduces no
new model selection, geometric premise or conclusion, and changes no sign,
readback, phase or central-reading clause. The subsequent run passed those
statement constraints but failed on unknown chart-variable references in the
proof bodies, followed by argument-type errors.

The current Native repair places the original complete geometric argument block
explicitly on each of its five theorems and removes the shared block and `include`
commands. Each new argument block is identical to the prior one up to whitespace,
in the order `S β hβ hCompact hInterior ℓ C hSource hGraph u a₀ hCentre hNorm`.
The dependent source and graph equalities still refer to that same chart `C`.
All existing sequence arguments, result clauses and proof bodies are unchanged.
This comparison establishes preservation of the intended mathematical premises;
it does not assert a diagnosis of the earlier elaborator's internal binding
behaviour. The Native hash above records this explicit-binder candidate, compared
against source commit `329f1f82f3eaee52fc2dd83aa37ac1809e291787`. Fresh compilation
and final compiled-type review remain pending.
