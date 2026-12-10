# Independent review of the fifth ordinary compiler repair

**Result: PASS for the exact two-site proof repair. No successful compiler result or fresh-audit acceptance is claimed for the candidate.**

Reviewed [7c8987eafab99e4f6a5b7efa081a5d9e8e0054f2](https://github.com/gexahedron/unit-vector-flows-lean/commit/7c8987eafab99e4f6a5b7efa081a5d9e8e0054f2), tree `52a4e17841df7407f4fb7c1a55274ec210cfd929`, direct parent `ffa077e603dbd4ffe7b4b7f7c1b2534bd697c8a7`. It adds only three research files under `docs/research/continuation-readout-retention-6e96/ordinary-fifth-compiler-repair-candidate/`.

The candidate `NativeContinuationPreglueOrdinarySpliceRecovery.lean` has 21,086 UTF-8 bytes and 364 LF-terminated lines, SHA256 `b831b36b0e2e2cf5f5f7a1fd91cf19b297efcd06666b08d3065cf1b1fa98e19a`, Git blob `6a1aa6b357ab3b5402104d2e855ef5efd6cfd549`.

## Original failure binding

I independently fetched the complete original log from [run 48601565607, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48601565607), job 149349305273. Its 153,377 UTF-8 bytes have SHA256 `5044b9b2b17be271545b556942f8f23f92f003f93567b19963e045598551d542`.

That run used proof ffa077e6 and orchestration `66196bede406e41f5196de01dc8a7dd7630a0362`. The only remaining reported owner errors were the two positive smoothness proofs at lines 315 and 340. The local e had unfolded, but the expected ContDiffAt function still displayed the partially applied positiveOrdinaryAmbientDifference wrapper. The earlier unused-instance warning was absent. There was no fresh replay or audit acceptance.

## Exact repair and mathematical identity

Each of those two proof blocks now states its goal with the literal lambda from the exposed definition of positiveOrdinaryAmbientDifference. At source point z, and then at the nearby source point q, the lambda is the actual positive preglue ambient value minus the original ordinary ambient value at r - (R, 0).

The following simplification uses the unchanged subtraction-to-addition, product-negation and zero-negation lemmas. They normalize r - (R, 0) to r + (-R, 0), exactly matching the existing translated-difference smoothness theorem with its original shift -R.

I read the complete definition in the immutable AmbientOrdinaryDifference source, SHA256 `269a460507e79d3824b495f7c6957f32de9dea91f5a92dc0b6537cb13cbb826b`. It is already in an exposed public section. The repair therefore needs no new import, no sphereProductInclusion unfolding and no visibility change. It makes the intended function explicit at the tactic goal.

Both original smoothness inputs, the same actual preglue and ordinary maps, the original z/q memberships and the same parameter R remain unchanged. The proof continues to use the original Q, chart C, radius, rate and numerical weight.

## Mechanical preservation and qualification

Replacing precisely the two new explicit-goal blocks by their old simp-only lines reproduces every byte of the previous Recovery source, SHA256 `59bd86945dda19cc8a5d3d9954079433af71f887cc721e04a74cab090cc067c7`. Each replacement occurs exactly once.

Every public and private declaration header, definition, assumption and conclusion is unchanged. All other proof text, imports and options are unchanged. No companion owner, audit, manifest or controller is modified by this source checkpoint.

The repair directly addresses the actual function-level mismatch. It does not establish that the next compiler run will pass, and it does not supply any new mathematical hypothesis or weaken the original smoothness assertion. Full fresh compilation, actual-origin audit and rendered-contract review remain required. The full breaking sliced-inverse action remains Open.
