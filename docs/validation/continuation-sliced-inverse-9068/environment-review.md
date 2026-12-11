# Continuation sliced inverse: environment and scope review

## Source and compiler

The isolated checkout began at `30dfdad5fc88cc08436c3f1e4a98f24134aad287`.
The compiler is Lean 4.36.0, commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, on Linux x86-64.
Exact compiler/configuration hashes and locked package revisions appear in
`environment.json`. The native artifact ABI key is
`46bc52e7df9951794fac271d46a5013a`.

All ten package source repositories were checked out at the revisions in the
repository lockfile. Builds use the unchanged `tools/lean/local_ci.py` wrapper
and its unchanged `ci.py` and `lean_gate.py`, with one compiler worker. Package
and project outputs belong to this isolated checkout; no mutable build directory
or arbitrary compiled project output was copied from another checkout. The
content-addressed native artifact cache verifies Lake recipes before restoring
matching outputs. Final fresh owned-root checks and exhaustive axiom audits are
separate requirements from that cache reuse.

The initial minimal closure is the quantitative split helper and
`JainFirst.StripGluingInverse`, with nine TauCeti modules beyond mathlib. Native
cache restoration was observed; the Algebra build completed successfully.
This observation is incremental compilation progress, not acceptance of the full
blueprint action.

## Native interface attachment

A textual import-closure inventory of
`JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces` at the source
commit counted 3,029 project modules, 2,894 TauCeti modules, and 8,693 mathlib
modules. The available project checkouts contained respectively zero and four
of these project oleans; the compatible local native cache contained only ten
project entries in total at inspection. A cold build of that native interface
was not started.

The subsequent remote search identified viable Linux dependency progress in
[run 48433059255, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48433059255).
Its successful `ContinuationEquationContinuity.FramesBackground` compilation
imports `UniformSections`, then `Offset`, `Restored`, and `Frames.Interfaces`.
All four of these original frame files have the same Git blob hashes as the
current source. The run failed later at a separate `EquationAdapter` heartbeat
timeout, but packaged its successful progress. Artifact identifiers, archive
digests and the exact source chain appear in `remote-checkpoint.json`; bounded
compiler-log evidence appears in `remote-checkpoint-excerpts.log`. The archive
was not downloaded because no native adapter compilation was scheduled and
local disk headroom is limited. Restore through the common native checkpoint
mechanism and let current Lake recipes verify inputs before using it.

These counts are dependency-planning observations, not a second artifact
admission mechanism. They do not prove any theorem or justify accepting stale
outputs. The standalone operator construction remains buildable independently;
the original native continuation attachment must be reviewed and validated
separately before the whole action is closed.

## Independent Algebra contract review

`Algebra.lean` preserves the literal derivative, physical phase, seed inverse,
and approximate translation column. The finite-phase theorem constructs an
exact kernel lift and proves surjectivity of the phase map on the kernel. A
finite-dimensional rank upper bound then gives injectivity. This proves an
inverse whose range equals the original phase kernel, augmented invertibility,
and the stated operator-norm bound. The one-dimensional specialization gives
kernel rank exactly one. No sliced inverse or injectivity on the phase slice
is assumed by this algebraic theorem.

The initial algebraic theorem still requires a seed right inverse, a
finite-dimensional kernel/rank bound, and phase-column smallness. Subsequent
owned modules may discharge these from explicit component hypotheses, but those
hypotheses must be instantiated on the retained native continuation families
before claiming closure of `continuation-maps--breaking-sliced-inverse`.

This review records the environment and the Algebra contract only. Final source
hashes, full-lane contract review, exhaustive declaration counts, and fresh
compiler receipts belong in the completed acceptance evidence.
