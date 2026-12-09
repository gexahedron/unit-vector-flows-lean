# Contingency: one diagnostic import pass for the owned implementation

This is a source-layout assessment, not compiler evidence. The 19 modular
implementation files remain unchanged and authoritative. No combined Lean
file or duplicate compiler invocation has been created. The immediate plan
is to wait for the observed staged `Regional` retry and hosted CI.

## Exact source order

Within `JainFirst.Unconditional.ContinuationCoherentClass`, the following
order respects every direct import between the owned implementation files:

1. `Regional`
2. `Compact`
3. `CompactGeometry`
4. `MovingNegativeDisplacement`
5. `MovingNegativeClocks`
6. `MovingNegativeClass`
7. `MovingPositiveDisplacement`
8. `MovingPositiveClocks`
9. `MovingPositiveClass`
10. `MovingRegional`
11. `MovingInstalled`
12. `MovingRetracts`
13. `MovingPreglue`
14. `MovingApplication`
15. `Choices`
16. `Paper`
17. `MovingChoicesInstalled`
18. `CommonNeck`
19. `NativeRecovery`

These bodies have 25 direct owned imports and 25 distinct direct external
imports. The owned bodies contain no explicit `private` declarations.

## Scope and import requirements

A prospective diagnostic generator would strip each initial `module`
command and import header, then hoist the external imports to one header.
It must preserve public import visibility and `import all` visibility
independently. When both strengths occur for an external module, retain
both `public import X` and `import all X`; an ordinary public import alone
does not make the imported private helper declarations available.

Each original body opens `@[expose] public noncomputable section` and lets
file end close it. A concatenation must restore those boundaries explicitly.
Wrap each complete original body in its own named outer section, retain its
original exposed noncomputable section and original namespace blocks, then
append one `end` for the exposed section and one for the outer named
section. This prevents section variables, local notation, local instances,
local instance attributes, open namespaces and option settings from leaking
to the next body's elaboration. Keep the existing axiom guards with their
original body. The namespace and all explicitly named declarations can
remain unchanged.

Anonymous local instances and generated helper declarations acquire names
and module origins in the diagnostic module. All named theorem origins also
change. The current audit expects 19 implementation owners and 71 required
named heads with their original owners, so it cannot certify a diagnostic
concatenation without an explicitly distinct diagnostic inventory.

## Benefits and limits

A single diagnostic body could report many owned elaboration errors after
one large external import pass, useful if import I/O continues to dominate.
It cannot establish that the 19 originals compile independently: the union
of all external imports exposes more global names and instances than each
individual module, and earlier concatenated bodies might mask an omitted
import. Original modular CI and the original exhaustive audit would remain
necessary for acceptance. Existing uncompiled external prerequisites still
need compatible verified outputs; concatenation does not remove that work.

Permanent consolidation into one owned implementation and one audit would
save import passes for final verification, but it would be a separate source
layout decision. It would require changing the manifest roots, exact owner
inventory, source-linked evidence and independent review, and removing or
replacing the duplicate original declarations. The current source-only
checkpoint preserves the modular implementation, so there is no need to
make that organizational change before receiving an actual Lean diagnostic.
