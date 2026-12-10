# Audit universe repair v3 — proposed, uncompiled

The compiler exposed a quotation-hygiene defect: the literal level `u` inside a term quotation becomes `u✝`, whereas the outer `universe u` registers the unscoped name. Pinned Lean.Elab.Level.elabLevel checks exact Name membership in levelNames; it does not erase macro scopes.

This patch constructs `auditUniverseName := `compactEscapeAuditU` as a known runtime Name, then obtains its exact level syntax through the pinned `Quote Level `level` instance. That instance quotes a parameter leaf with `mkIdent n`; splicing the resulting `Syntax.Level` into `Type $auditUniverse` preserves the known name rather than introducing a literal quotation scope. Pinned Lean's delaborator uses this same Type/level-antiquotation form.

Both complete expected contracts are elaborated under `Term.withLevelNames [auditUniverseName]`. The actual theorem's sole universe parameter is substituted with `Level.param auditUniverseName`, so the comparison remains genuinely polymorphic. No Type0 specialization, extra hypothesis, or guard removal occurs. The exact one-universe, theorem-kind, public-owner, closed-type, complete-type definitional-equality, all-origin, safety and recursive Std3 guards remain unchanged.

The full proposed audit and exact minimal diff are saved beside this report. Source bindings include the precise canonical input SHA and pinned APIs. No compiler, build, Git, model, network or canonical edit was performed by this agent; the coordinator should apply this patch to the matching audit input and run its single worker. This source repair is not itself a successful audit receipt.
