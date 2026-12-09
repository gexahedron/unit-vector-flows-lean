# Read-only assessment of Lean's incremental header snapshot

No compiler flags were changed and no snapshot invocation was performed for
this assessment. The exact local primary-source hashes are recorded in
`incremental-header-source-assessment.json`, tied to the already authenticated
pinned compiler. This is a possible acceleration for same-header retries,
not proof or performance evidence.

## Freshness of owned declarations

`Lean/Language/Lean.lean`, `truncateToHeader`, keeps the command state stored
immediately after imports. It replaces the command chain with a synthetic
terminal snapshot whose syntax is `.missing`, whose state is that initial
post-import state, and which has no successor. Elaborated owned commands
are discarded. The command parser therefore has no valid old owned command
body to reuse when the original source is subsequently loaded.

In the same file, `process.parseHeader` reparses the current header and
compares its trimmed syntax with the saved header using `eqWithInfo`.
Only a matching header takes the reuse branch. The current owned commands
are then parsed and elaborated from the stored imported state. A full
`--incr-save` snapshot is different and would allow command reuse; it is
outside this proposed workflow.

## Qualification requirements

The matching-header branch bypasses `setupImports` and `processHeader`.
Consequently, a new invocation's setup, elaborator options, trust level,
plugin choices and imported artifact identities are not compared with or
reapplied to the saved command state on that branch. A qualified producer
and consumer must therefore retain the identical compiler, libraries,
options, trust configuration, plugins, setup, relevant environment and
complete import header. Exact header bytes are a convenient sufficient
condition for its syntax and source positions to match.

`Lean/Elab/Frontend.lean`, `loadIncrSnapshot`, reads a companion `.deps` JSON
file containing artifact paths and maps those regions before reading the
snapshot. That metadata is not content authentication. The snapshot, its
`.deps`, all referenced artifacts, their source/configuration provenance
and the complete runtime must be hashed and checked by the existing
qualification layer. The same imported-origin and recursive axiom audits
must still run, and all owned declarations must be elaborated afresh.

`Frontend.setMainModule` updates both the environment's main module and the
auxiliary private-name prefix when loading under a different module name.
Keeping the intended module name fixed is the simpler producer contract.

`Frontend.saveSnap` serializes with `allowClosures := true`.
`Lean/CompactedRegion.lean` explicitly requires identical executables,
including dependent libraries, for this experimental representation.
`Frontend` also documents that initializer replay can theoretically diverge
for unusual initializers. An independently reviewed runner would need to
bind the exact runtime and initializer environment rather than treating
the snapshot as a generally portable cache artifact.

## Creation and expected benefit

The header-save branch in `Frontend.runFrontend` runs after
`waitForFinalCmdState`; the flag does not save immediately after imports.
A separate source containing only the byte-identical complete module/import
header can produce a snapshot without elaborating any owned declaration.
It can use an isolated source root retaining the intended module name and
the unchanged qualified import namespace. This would require its own exact
producer receipt and input inventory. It must not replace the real owned
source or count as that source's successful check.

On a matching-header retry, the loaded snapshot restores the already built
environment, constant maps and extension state. It bypasses the loops over
imported constants and names in `Lean/Environment.lean`,
`importModulesCore` and `finalizeImport`. This could reduce the observed
repeated paging during import construction. It still maps dependency
regions and reruns the relevant initializers, and the first snapshot
creation still incurs import work. The speedup is presently an inference
from the implementation, not a measured result.
