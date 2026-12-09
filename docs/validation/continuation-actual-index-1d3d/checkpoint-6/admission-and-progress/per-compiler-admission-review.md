# Independent source review: per-compilation admission

Reviewer: `/root/ownership_and_target`, 9 December 2026.

**PASS for the candidate at SHA256 `e1b54f9f2f3507dc6f21c2ba13e982046e5d08875c558049d88fabcbdfa27e86`.** This is a source review, not a compiler receipt or a claim that the candidate has already been installed.

Compared with the loaded `f07567a60b85506ef35e924e2f494725389d88ada148544d1a070b3cf463e3c3` driver:

- The private invocation lock remains held across the invocation. Each proof-elaborating compiler separately acquires shared slot 0; source/artifact hashing, receipt processing and the next module occur after its release. Dependency/version probes remain outside shared admission, matching the maintained common-gate policy.
- A worker waiting for admission publishes that state and can honor the pause marker without launching a compiler. Request, acquisition, wait duration and release times are retained; the compiler start time is reset after admission.
- Normal exit waits for the compiler before closing the slot. The handled-exception path terminates, then kills if necessary, and waits before releasing it.
- The reviewed revision explicitly passes both the shared and private lock descriptors to the Lean child. This corrects the initially identified driver-death gap: if the Python driver is killed while Lean survives, the child retains the locks until it exits.
- Direct optimized-Python invocation is rejected before the assertion-based qualifier can run. This does not replace the separately needed guard in a wrapper which imports this module.

The mathematical source paths, compiler arguments, source/input stability checks, six-output requirement and acceptance boundaries are unchanged. I parsed both Python files and inspected the diff. I did not run a compiler, perform a heavy rehash, install the candidate, or exercise process-kill behavior. Installation should occur only after the currently loaded invocation has reached its clean pause boundary.
