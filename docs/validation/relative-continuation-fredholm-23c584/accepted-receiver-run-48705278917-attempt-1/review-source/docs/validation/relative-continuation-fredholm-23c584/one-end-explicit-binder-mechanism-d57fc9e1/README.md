# Endpoint premise binder mechanism

The failed exact 03c5 run still reported the four original endpoint instances as unused automatic section variables. Candidate `d57fc9e10833c89efa8e28a1f82a151204d36eb6` states those same assumptions directly as anonymous theorem instance binders. It changes neither a mathematical premise nor the theorem conclusion or proof, and it disables no linter. Both actual Moving consumers use ordinary inferred-instance application. Implicit binder order/names may change; full-type byte identity is not asserted.

The two tiny source files here reproduce only this Lean mechanism, with no project imports. The initial 256 MiB runs encountered the local kernel memory cap, so they supply no successful result. At 512 MiB, the baseline exits 1 with exactly the four unused-section-variable diagnostics, while the direct-binder version exits 0 with an empty log. Both use the exact pinned compiler and `-DwarningAsError=true`, with a 20-second external bound. All source, output and command receipts are retained, including the unsuccessful low-memory runs.

Inspection of the pinned compiler's `Lean/Elab/MutualDef.lean` distinguishes the collection of included section variables from the subsequent unused-section check. The observed core-only comparison is the empirical justification for changing binder placement. It is not a compilation or axiom audit of the actual OneEnd module.

The candidate remains pending the complete project gate and independent actual-output review. No action, PR or blueprint acceptance follows from this mechanism check.
