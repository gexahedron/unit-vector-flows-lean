# Bounded area-degree elaboration probe

This temporary diagnostic isolates the inference causing the ActualClasses
conclusion timeouts. It does not validate or accept the registered area-degree
action, and it does not replace the nine implementation/audit roots, fresh
checks, exhaustive axiom audit, or independent contract/evidence review.

`ApplicationProbe.lean` keeps the original area/evaluation maps and original
class expressions. It compares ordinary typed function applications with direct
LinearMap applications after supplying the original class's implicit index,
form, and continuation data explicitly. The probe alone has the stricter
500,000-heartbeat cutoff. Four stage messages identify commands reached;
reaching a later stage does not show earlier declarations succeeded if the log
contains errors. Lean's `--profile` output supplies declaration timings.

The separate PR125-only workflow restores the existing compatible cache, then
uses the unchanged `tools/lean/ci.py plan` and `build` commands for exactly Core
and ActualTransverseCorrection. This performs normal Lake input checking,
native cache materialization, and common worker admission before the probe.
It does not request a base-wide plan or save a remote cache.

The runner uses the unchanged common worker gate, namespace borrowing,
dependency-companion hashing, and logging functions. The probe runs with
`warningAsError=true`, one worker/thread, and the usual hosted 10,000 MiB cap.
Its source, compiler/configuration, prerequisites, and direct imported
companions are checked before/after. A successful diagnostic is still not an
action acceptance result.

Artifacts are named `collared-area-degree-diagnostic-only-63e3-RUN-ATTEMPT` and
retain the exact committed probe, stage/profile log, original event base,
actual integration base, source/compiler/import/output hashes, prerequisite
build report, and explicit diagnostic-only outcomes, including after failure.
The action's contribution manifest, common build gates, implementation files,
and full acceptance workflow are not modified by this package.
