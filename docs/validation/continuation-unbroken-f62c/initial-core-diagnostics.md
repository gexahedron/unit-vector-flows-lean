# Initial core diagnostics and narrow source repair

Initial core run: https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48470597779
Attempt: 1. Job: 148893527271.
PR head: 21d6591bcb86ede0d0a8735dd529c3da45044109.
Checked synthetic merge/source: f3e969e86be9d703b1d2486a1b48a695d6d9bb36.
Base and restored main cache: 717b24503cb7d36351ad7780c12c8680666de581.

The raw job log reports that Generic built incrementally (4.0 seconds). Tails was rejected under --wfail for the style.haveILetI warning on letI. Main could not synthesize Subsingleton (Fin (0 + 1)) at three uses; its endpoint simplifications also used deprecated dif_pos and left dependent conditionals after rewriting equality to True. The fresh phase and exhaustive audit were not reached. This is diagnostic dependency progress, not accepted evidence for the eight-root contribution.

## Repair

Tails now uses the linter-prescribed anonymous let for the already supplied Finite proof.

Main proves each centre index equals the recorded zero index directly: Fin.ext, the two original Fin bounds, and omega. Both endpoint proofs then simplify their original dependent condition using dite_eq_left on that exact equality. The residual-window specialization uses the same centre equality. No theorem statement, hypothesis, chosen data, subsequence, endpoint path, weight, geometric law or index carrier has changed.

The repair was independently reviewed by gap_audit against the pinned HaveILetI linter and existing Chain.lean uses of dite_eq_left. Root applied and read the exact two-file diff; git diff --check passed. Neither this source review nor the initial Generic incremental result substitutes for the full fresh eight-origin/audit run.
