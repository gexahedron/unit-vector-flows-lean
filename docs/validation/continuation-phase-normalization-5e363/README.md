# Continuation breaking phase normalization

Claim: [#215](https://github.com/gexahedron/unit-vector-flows-lean/issues/215).

Action: `continuation-maps--breaking-phase-normalization`.

**Status: Open; final validation is pending.** All seven implementation sources
and both audit sources are written. No active blueprint promotion has been made.

## Mathematical construction

The construction consumes the original phase-slice fields and broken-convergence
readings. It retains the same continuation problem, autonomous representative,
fixed physical phase, weight, full endpoints, frames and correction family.
The actual inverse-chart derivative and original covector normalization give
phase derivative one along the limiting autonomous strip. Continuity and the
intermediate value theorem then construct small phase-return shifts `q_n -> 0`
on the supplied sequence. A continuous return function is not an input.

For negative centres `a_n -> -infinity`, set `R_n = q_n - a_n`; the readback is
`v_n(s-R_n,t)`. For positive centres `a_n -> +infinity`, set `R_n = a_n - q_n`;
the readback is `v_n(s+R_n,t)`. In both cases `R_n -> +infinity` and
`R_n - |a_n| -> 0`. Neck positivity, membership in the original phase domain
and exact phase zero hold for all sufficiently large `n`. This eventual
quantifier makes the local phase argument explicit.

The normalized end reading still converges to the same autonomous map in the
compact-open topology. The argument uses the original compact-window strip
convergence and takes no further subsequence. The central continuation reading
remains at centre zero, with the original sequence unchanged.

## Ownership

New mathematical sources belong under
`JainFirst/Unconditional/ContinuationPhaseNormalization/`. The physical phase
construction, its equation-continuity predecessor, all native corrections,
inverse, recovered index, injectivity, local fullness and disc actions remain
with their existing owners.

## Validation status

Six implementation modules have warning-clean incremental Lean passes: the
generic signed-neck core, local scalar root selection, phase-return application,
phase domain, inverse-chart derivative and normalized phase integral. `Native`
awaits fresh validation of its explicit-binder repair. Earlier Native candidates
failed first on model inference and then on chart-variable references in proof
bodies; the two source repairs do not yet constitute a compiler pass.

The complete contribution awaits fresh strict checks of all nine roots, the
exhaustive actual-origin, recursive-axiom and exported-type/body audit, and
independent executable-evidence review. Source-contract review is complete; it
does not replace these gates. The action remains Open.

See the [original action](original-contract.json), the
[manuscript and geometric-source review](paper-contract-review.md), and the
[original-phase and generic-source review](upstream-reference-review.md).
The original phase-slice and index-one broken-convergence prerequisites are
preserved. The manuscript needs no change for the explicit eventual quantifier.

Starting main: `57f24704ded209067fedc2274e8fd002353759b1`.

Reuse the established Lean 4.36 Linux runtime and compatible content-addressed
cache through `tools/lean/local_ci.py`; private outputs and receipts stay in this
checkout. Failed donor builds provide cache progress, not proof acceptance.
