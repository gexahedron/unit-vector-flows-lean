# Independent original-contract preflight

Reviewer: coordination subagent, independently assigned by the root.

Baseline: `3743428f6731f92240cbec759b8eb67904d9543e`.
Claim: issue #198, `continuation-maps--breaking-value-uniqueness`.
This is a preflight mathematical review, not compiler or implementation acceptance.

## Original contract

The supplied correction family, original positive weight, full chords,
continuation datum, moving boundary tracks, retained frames, literal restored
equation, physical one-phase slice and coordinate region must remain the same.
For every required selected continuation problem, one positive value tolerance
and a later neck threshold must suffice for its entire finite allowed breaking
carrier. Every zero in the full coordinate region and original one-phase slice
whose continuous coordinate values have supremum norm at most the tolerance
must equal the originally supplied correction at that neck.

The original five prerequisites are preserved exactly:

1. `continuation-maps--breaking-coherent-corrections`.
2. `continuation-maps--breaking-nonlinear-remainder`.
3. `continuation-maps--breaking-uniform-frames`.
4. `continuation-maps--breaking-phase-slice`.
5. `continuation-maps--breaking-equation-continuity`.

Their complete original records and the manuscript digest are preserved in
`original-contract-baseline.json`.

## Approved mathematical route

Write `F_R` for the actual restored section, `D_R = DF_R(0)`, `Q_R` for
the retained right inverse, and `N_R(z) = F_R(z) - F_R(0) - D_R z`.
The compact fixed coefficient data of the retained frames give a value-form
estimate `norm N_R(y) <= 2 L norm(values y) norm y` on the original tube
region whenever the values lie in one smaller fixed fibre ball. The unknown
state is not assumed to be small in the source Sobolev norm.

Because `D_R Q_R = id`, the operator `Q_R D_R` is the identity on the
range of `Q_R`. The original phase-slice inverse identifies that range with
the exact original physical phase kernel. For any zero `y` in that kernel,
`y = -Q_R(F_R(0)) - Q_R(N_R(y))`. A sufficiently small value tolerance
therefore gives `norm y <= 2 norm(Q_R(F_R(0)))` in the same original completion.

No additional residual-decay premise is necessary. For the supplied selected
zero `x_R`, its range membership and equation imply
`Q_R(F_R(0)) = -x_R - Q_R(N_R(x_R))`. The existing quadratic remainder
estimate, the retained uniform inverse bound, and `norm x_R -> 0` imply
`norm(Q_R(F_R(0))) -> 0`. The selected correction's exponential estimate
already supplies this norm convergence.

It is mathematically sound to avoid a stored Newton uniqueness premise and
prove a stronger universal statement about any supplied vanishing family of
zeros in the same inverse ranges. Choose a sufficiently small source radius
inside the original quadratic-estimate ball. The preceding absorption puts
every admitted value-small zero in that radius after one later neck. The
supplied selected zero is in that radius as well. The quadratic difference
estimate and `y - x_R = -Q_R(N_R(y) - N_R(x_R))` then force `y = x_R`.
This route does not select a replacement family.

Per-breaking constants can be combined over the original finite allowed
carrier by taking a positive lower bound for tolerances and an upper bound
for neck thresholds. Finiteness of all parametrized strips or Hilbert
parameters must never be assumed. The finite carrier must remain the one
supplied by the original prerequisite.

## Required source-level checks

- The derivative in both the value and quadratic estimates is the literal
  derivative of the same original restored section at zero.
- The preglue residual remains present and can be nonzero.
- The right inverse in the absorption identity is exactly the same inverse
  used for the selected correction and the physical slice.
- Source norms are the published original `StripW1p` norms, with the original
  fixed weight and time coordinate; the target is the original `StripLp 4`.
- No source-norm smallness hypothesis is added for the unknown zero.
- The supplied correction is retained, and any later threshold restricts its
  domain without replacing its values, inverse, frames or phase.
- Original compact and moving cases, both signs and moving directions, and
  every required member receive literal applications of the universal
  theorem to their supplied frames.
- If public definitions package original hypotheses, their complete bodies
  must be audited to rule out a hidden assumption of the target uniqueness.

## Original coherent-family API and dependency boundary

PR #193 currently has head `fad1dfdc9ab55bcd47ef39905b62b969df99fc2f`.
Its unaccepted `ContinuationCoherentCorrections.FiniteFramedCorrections`
retains the original heterogeneous family and inverses. Its
`family.correction_spec` exposes the original state, original equation,
range membership, exponential norm estimate, small source-ball membership,
and Newton uniqueness. `FramedSliceInverse.range_eq` identifies the same
inverse range with the original physical phase kernel. Those fields suffice
for the proposed universal theorem by projection and elementary exponential
convergence alone.

These unfinished peer sources must not become an undeclared accepted
dependency. A proof quantified over the arbitrary original supplied frame
family and correction data can land independently. A later concrete adapter
to PR #193 can be separate and must retain that exact original family.

## Manuscript correspondence

The current manuscript invokes ordinary continuation breaking/gluing and
its weighted boundary identities in the fixed-boundary Floer discussion
and in the moving-comparison argument. It describes the physical compactly
supported phase in its isolated-orbit argument. It does not state the
value-uniqueness estimate separately. The proposed estimate is an analytic
deduction supporting those gluing assertions and introduces no changed
mathematical premise into them. No manuscript amendment is indicated by
this preflight review.

## Ownership

A fresh GitHub issue search for the exact action returned only our issue
#198. The separately owned correction, continuity, phase, index, energy and
disc lanes remain untouched. This review author has not edited proof modules.

## Acceptance boundary

Final acceptance still requires review of the actual completed source,
full public statements and semantic bodies, exact strict compiler output,
recursive axiom inventory, and the final current-main diff. This document
does not supply any of those later gates.
