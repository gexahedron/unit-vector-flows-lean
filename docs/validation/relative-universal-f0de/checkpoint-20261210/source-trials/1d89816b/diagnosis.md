# d275 literal-section elaboration trial

This candidate is a source trial, not a compiler or proof acceptance. It changes only the proof-body elaboration and theorem-local compiler diagnostics of `RetainedMovingCoefficientPacket.section_onto_of_geometricFredholm`.

## Observed failure

The authenticated d275 run `48547534492` produced artifact `16407509765`. Its 418-byte consumer log has SHA256 `2761bc2aea95fd808fa26220dc36c964483fae64adef5b80bda899eb225437f3`. The sole diagnostic is a deterministic timeout at `whnf`, at consumer line 195:8, after the existing 6,000,000-heartbeat limit. The consumer exited 1 after 724.9336 seconds with stable inputs. Forty-three fresh roots passed; the consumer failed and Audit remained blocked.

The reported source SHA256 is `a8f03de32580b198474d867383771a7f10a98778bcb499a1a0ec891d6143851c`, Git blob `d01e82743b2e24735293151db74421ab73d8a059`. The previous class-goal errors do not appear in this log. That absence is not complete consumer acceptance.

Line 195 applies the already accepted core theorem `retained_moving_section_surjective_of_geometricFredholm`. The log does not localize the cost further within elaboration of that application. In particular, it does not establish a dictionary mismatch, an incorrect geometric premise, or a need for a larger resource limit.

## Exact source comparison and bounded change

The packet's `sectionMap` is defined literally as its reference tube's `spatialRelativeSection`, with the same background, domain, domain openness, base parameter, principal and zeroth coefficients, smoothness proofs and radius `|p₀.1| + 3`. The accepted core theorem's local `Ψ` uses those identical arguments. Its Fredholm input fixes the same relative pair and differentiates the same state-plus-real-neck map. Its conclusion is the full derivative of that same section. No state-Fredholm premise is added.

The trial first runs `dsimp only [RetainedMovingCoefficientPacket.sectionMap] at hGeo ⊢`. It then binds the original core theorem application, with every argument unchanged, as `have hOnto := ...`, and finishes with `exact hOnto`. This requests literal-wrapper reduction explicitly and removes the final goal's expected-type pressure while Lean infers the core application's result. Whether it resolves the timeout remains a compiler question.

The actual compiler hint requests `set_option diagnostics true`. The candidate scopes that option to this one theorem, so a surviving timeout can report more detail. The subsequent packet-existence theorem is outside that scope. No heartbeat, instance-search or memory threshold is changed.

The exact inverse removes this single scoped option, removes the single `dsimp only` line, changes `have hOnto :=` back to the original `exact`, and removes the final `exact hOnto`. It recovers the complete failed d275 consumer byte-for-byte. Imports, all public statements, instance bodies, packet fields, the single retained reference/coefficient construction, Audit and controller/manifest remain unchanged. No local Lean process was run; fresh full seven-origin and 24+1+1 Audit evidence is still required.
