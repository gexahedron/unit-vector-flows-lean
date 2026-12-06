# Sixth conservation run: reviewed resource repair

This directory preserves the pre-activation code review, exact patch, synthetic
harnesses and results. These files grant no Lean compiler or proof credit.
The exact unified diff is stored in repair.patch.base64; decoding it reproduces
the patch SHA-256 recorded in VALIDATION.json.
The active runtime change is limited to the two scripts and workflow listed in
VALIDATION.json. No mathematical source or source/compiler epoch changed.

The snapshot records 23 passing synthetic tests, including an independent rerun.
The harness never executes Lean. It loads only selected builder definitions into
fake compiler/scheduler fixtures and separately checks the offline validator.

The recorded test layout is a scratch directory with the thirteen candidate
helper/workflow files under its own .github tree, a sibling ci-worktree containing
baseline commit 49d72d46b34dda176691b6569e4bd24773d4335f, and a sibling
ci-run-47634734963/diagnostics.zip. The harness authenticates that original ZIP
against its provider SHA-256 before reading the full source DAG. This directory
does not include the ZIP or duplicate the thirteen runtime files; it is a record
of the performed review, not a claim that those historical inputs are embedded.
The artifact identity and retained raw failed-invocation evidence are recorded
in the conservation proof branch.

The false activation and acceptance fields in the copied preparation records
refer to their creation time. Actual publication, run identity and any eventual
proof acceptance are recorded separately after observation.
