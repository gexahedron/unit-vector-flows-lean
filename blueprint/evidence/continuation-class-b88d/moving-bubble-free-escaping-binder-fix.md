# Moving class readout: explicit escaping-proof binder

Source file: `JainFirst/Unconditional/ContinuationLevelClass/MovingBubbleFreeClassReadout.lean`.
Diagnostic checkpoint: `91a17ede16100ea41d8fa54cfe7dfef8a3c06fcf`.
Manual run: 48553176861, attempt1, job149175311776.
Before blob: `88c90085f78a86285f74f96e85fc0894983ec5f3`.
After blob: `8b47d94efbf3e869c09615859902142d07f941b1`.

The live compiler block reports an unknown `positive` in the first trailing tactic block, whose actual goal is the negative exact endpoint ray, followed by a positive-ray/negative-ray mismatch. The separate escaping-input hole under `fun positive ↦ ?_` was deferred, so the subsequent outer bullets did not refer to the intended goals.

The replacement puts precisely the same escaping extraction proof directly inside `fun positive ↦ by ...`. Its Boolean argument is then in scope and its expected type is the actual hEsc argument of matchedConfined_eventually_coefficientClass_of_no_punctures. The final two outer bullets remain the unchanged false/true exact endpoint rays.

No statement, import, proof guard, geometric witness, sequence, compact carrier, label, energy threshold or class sum changes. The selected escaping limit is still obtained from retained_cylindrical_escaping_limits with its own positive threshold and le_rfl; the same strict selector, concentration set and native limit are retained.

Independent source review is recorded in blob `e0901025e41176bcc62dbe621b4b8daa6c3d5c73`. This receipt records the bounded observed compiler block and the source correction; it does not claim a complete raw-log review or successful kernel compilation. Full diagnostics, fresh owned-root checks, exhaustive actual-origin checks and executable review remain separate requirements.
