# V13 SelectedIdentityAdoption warning repair candidate

Base proof commit: `688b8046af161c69431035ddbeb714a6d1b4ec11`.
Actual hosted run: `48519803543`, helper prefix `3937973b`.

This is an uncompiled candidate. No active source, refs, inventory,
blueprint status, paper, or publication-preparation file is modified.

## Actual evidence

The preserved authenticated owned-14 compiler log is 3,383 bytes, SHA256
`6faacf81affaefaa2ef6853c7ee589e37c2a093042defcaffb5bed25a0378588`.
Its only diagnostics are the unused `<;>` and unreachable `ring` at line
374 in the incoming profile equality. The complete log reports only
linter warnings; `--wfail` rejects them. There is no strict-root,
fresh-build, Audit, or action acceptance from that run.

The earlier finite-energy, dependent-profile, strip registration, and
zeroChosen map/frame errors no longer appear. The observed owned cohort
is 13 passed, one failed under `--wfail`, and one downstream root blocked.

## Exact repair

Delete only the nine-byte suffix ` <;> ring` from the incoming profile
`simp` line. The actual compiler reports that this `simp` already closes
all goals and that `ring` is never executed. Every other source byte is
unchanged. No linter is disabled, no option changes, and every public
statement, original selected packet, radius, limit, weight, parameter,
full-chord quantifier, and proof premise remains unchanged.

`original/` holds the exact source688b file. `candidate/` contains the one
replacement. `repair.patch` records the sole line change. The manifest
binds both source files, patch, raw log, and this note by SHA256 and Git
blob ID. The candidate needs an actual strict compiler rerun; final
MovingSelectedAttachment and fresh/Audit acceptance remain pending.
