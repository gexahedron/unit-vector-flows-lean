# Continuation breaking phase normalization

Claim: [#215](https://github.com/gexahedron/unit-vector-flows-lean/issues/215).

Action: `continuation-maps--breaking-phase-normalization`.

This contribution retains the original continuation problem and autonomous end
representative, the same fixed physical phase, weight, full endpoints, frames and
correction family. Its only geometric inputs are the original physical phase
slice and the compact-window end convergence of the original sequence. The
central continuation map is never translated.

At a negative breaking, a continuous small phase return `q_n -> 0` changes the
original centre `a_n -> -infinity` to the neck `R_n = q_n - a_n`. At a positive
breaking, `a_n -> +infinity` gives `R_n = a_n - q_n`. Thus `R_n -> +infinity`
and `R_n - |a_n| -> 0`, and the retained phase is exactly zero on the signed
end readback. The proof must use the compact-open topology on the physical strip;
uniform convergence on the entire compactified square is not an allowed input.

## Ownership

New mathematical sources belong under
`JainFirst/Unconditional/ContinuationPhaseNormalization/`. The physical phase
construction, its equation-continuity predecessor, all native corrections,
inverse, recovered index, injectivity, local fullness and disc actions remain
with their existing owners.

## Validation status

The generic signed-neck core, local scalar root selection, and phase-return
application have passed incremental Lean checks. They use the original sequence
and need a normalized derivative only at its limiting map. The actual tubular
derivative and native continuation application are in progress. Final fresh
checks and acceptance remain pending; the original action remains Open. The exact original contract is saved beside
this file. All implementation and audit roots must receive fresh strict checks,
an exhaustive actual-origin/axiom/type audit, and independent original-contract
and executable-evidence review before status publication.

Starting main: `57f24704ded209067fedc2274e8fd002353759b1`.

Reuse the established Lean 4.36 Linux runtime and compatible content-addressed
cache through `tools/lean/local_ci.py`; private outputs and receipts stay in this
checkout. Failed donor builds provide cache progress, not proof acceptance.
