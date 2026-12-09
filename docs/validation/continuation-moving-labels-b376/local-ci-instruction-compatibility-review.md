# Independent review of the later local-build instructions

I independently retrieved and read the following exact public files at main
commit `a288d3696904c763b280d842895a7d1d955650ad`:

| File | Git blob SHA1 |
| --- | --- |
| `AGENTS.md` | `e3eea0585ed8d7980872d63438d6e1a58bc98fac` |
| `docs/build-cache.md` | `062e929ef638f7601ca8d41121fd274e5a747a66` |

The new general local-workflow rule uses `tools/lean/local_ci.py` to select a
shared artifact cache while keeping each checkout's plans, logs and strict
outputs private. It also tells contributors to preserve the pinned `ci.py` and
`lean_gate.py` drivers unless a separately reviewed controller update requires
a change.

The referenced build-cache document explicitly preserves existing branch
validation recipes. It separately keeps the unchanged direct `ci.py` interface
for hosted CI and archived replay controllers with their explicit state/cache
configuration. It requires manual native producers to retain explicit
single-worker coordination until migration.

The moving-label contribution already has a source-pinned, independently
reviewed common fresh-check launcher, an isolated checkout, qualified compatible
dependency progress, an explicit state/cache namespace, a shared compiler slot,
and archived controller identities and historical records. The contribution's
current proof source is
`863f809080d7226119f55e3000227c1b39029333`. Continuing that preserved validation
recipe for its final complete four-root gate is within the documented retained
workflow. Retrofitting the new wrapper into a frozen recipe would change the
evidence producer unnecessarily.

This application does not discard the new instructions. It relies on their
explicit retained-recipe provisions, keeps the common driver and gate unchanged,
and preserves the shared single-worker limit. Later ordinary local build and
checkpoint work should use the new wrapper. No ad hoc full cache copy, shared
mutable build directory, cold rebuild or unqualified project seed is justified.

The separate diagnostic controller remains local diagnostic progress. Its
checked overlay reuses only source-identical, hash-verified passed artifacts and
does not mutate old common-run records. It cannot replace the final common gate
or grant mathematical acceptance.

**Conclusion:** the later instructions do not require altering this already
pinned validation recipe or restarting compatible dependency work. Actual
successful four-root execution, full actual-origin/type/body/axiom review,
original-contract review and final integration review remain mandatory.
