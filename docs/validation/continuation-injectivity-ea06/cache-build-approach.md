# Continuation injectivity: private cache and compiler boundary

This contribution uses an isolated source checkout and a private artifact
namespace. Cache reuse supplies dependencies only. An action status requires the
separate exact original-contract review, fresh owned-root checks, and exhaustive
axiom audit.

## Reused producer

The project donor is the source-qualified, native Lake `--no-build --rehash`
producer at proof commit `0ac9ed514b9c7d2f98629ae96fb9babfed430372`, hosted workflow
[48236704589, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48236704589)
with controller commit `3ff45b9f05951aacf3dc135c699414582e655c1d`. Its earlier
progress donor was run `48169698680` at
`8dff0128950400292d98f16e584be93e058ac31e`.

The independently reviewed producer manifest SHA256 is
`9039886e9de6ee88bcc85a40200ea0170920caa40da14abb5064c9850f57491b`.
Its manifest binds the source graph, original direct-source inputs, native
hydration receipt and inherited artifact map. Every reused project module must
match its current source and direct project-import graph. Reuse is closed under
project dependencies. All six output facets are checked: `.olean`,
`.olean.private`, `.olean.server`, `.ilean`, `.ir`, and `.ir.sig`.

The external package artifact inventory is bound by SHA256
`de2a5497c5225def49e8577e556c801da2a416b132b1e8dca693bcd79e145f3a`.
The checked package commits equal `lake-manifest.json`; Git inspection disables
optional locks to keep the donors read-only.

## Compiler and standard library

The official Lean 4.36 Linux compiler binary SHA256 is
`db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`.
The complete official archive SHA256 is
`2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`.
The independent runtime inventory is pinned by
`0110afd45f743f85e7e5bb1a5ad52406524157d9e74766efc054ec3c56a8b31d`.
The preparation verifies 18,209 retained runtime members. The 52 omitted files
are nonruntime static archives, auxiliary executables, or their build support;
they are listed in the runtime qualification receipt. The fresh wrapper checks
the entire retained runtime both before and after the common gate.

## Local controller

`tools/lean/continuation_injectivity_ea06_build.py` checks the pinned inventories,
creates private read-only references to qualified dependencies, and compiles
unqualified prerequisites or owned sources into private mutable destinations.
Its diagnostic receipts bind the module, exact compiler recipe, source, direct
import artifacts, exact six output paths, compiler, log and helper identity.
A passed diagnostic is progress, not the common fresh acceptance check.

`tools/lean/continuation_injectivity_ea06_fresh.py` checks the contribution scope
and dependency receipts, then invokes the unchanged repository
`tools/lean/local_ci.py plan` and `_strict` commands. It does not replace
`ci.py` or `lean_gate.py`. The common gate excludes all owned outputs from its
borrowed namespace and recompiles every owned implementation and audit module.
The wrapper binds and rechecks the full transitive source/configuration,
compiler/runtime, helper and dependency-artifact boundary around that gate.

Both diagnostics and the common gate use the same single-compiler admission
slot at `/home/agent/jain-shared-lean-slots/0`. Donor sources and artifacts are
never compiler destinations.

## Storage boundary

The private namespace and diagnostic outputs are under
`/home/agent/jain-ea06/build`. The common strict state is under the separate
private path `/workspace/library-files/jain-ea06-common`, on the same filesystem
as the donor artifact bodies. This allows the unchanged common checker to use
private hardlinks to inherited artifacts without copying gigabytes into the
memory filesystem. The common checker removes its borrowed links after a
completed run. Fresh owned outputs, logs and receipts remain private.

The concrete root list and final compiler results belong to the contribution
manifest and evidence packet. This document does not mark the mathematical
action complete and does not claim that intermediate alignment lemmas provide
the missing original phase-sliced neck-injectivity argument.
