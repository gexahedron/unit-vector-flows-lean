# HALF16: bounded source repair candidate

This research-only checkpoint responds to the original failed HALF15 run48722618162/1 at proof469b. It modifies two source owners and preserves the other ten owned roots, audit, parser, manifest, build options and all original geometry.

The residual covariance owner receives one scoped `omit [DecidableEq E] in` at the public theorem reported by the unused-section-variable warning. This removes that unused requirement from the exported signature. Its explicit statement and proof are unchanged. The linter remains enabled, and the known four actual applications do not supply the omitted instance explicitly.

The reader correction owner replaces captured aliases in its three ambient data/model blocks with their literal original types, and declares the original P directly in the private helper whose failed context lacked P. Its two strip variables are explicitly `Floer.Strip`. It also opens `Matrix.Norms.Operator`, the scope used by the defining matrix-feature and mixed-stage readout APIs. All public declaration/proof blocks and all proof bodies remain unchanged.

The intended original C/W/δ, Hamiltonian, full branes, maps, frame and radii are preserved. No zero residual, target bound or inverse is added as an assumption. The typed binder and instance repairs must still be tested by the next reviewed compiler attempt; no successful repair is claimed.

`SOURCE-DIFF.patch` and `SUBSTITUTIONS.json` give complete reversible edits. `PROVENANCE.json` distinguishes the deliberate one-instance public generalization from the unchanged mathematical hypotheses and the unconfirmed elaboration hypotheses.

Only the previously permitted selected diagnostic excerpt and bounded binding are included. The full job and indexed incremental remain internal; their publication was rejected and is not rerouted here. No archive, full job, raw audit, index or checker output is exported.

No controller, production-source mutation or activation is included.
