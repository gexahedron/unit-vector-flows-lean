# Exact-central auxiliary cutoff candidate

Status: UNCOMPILED RESEARCH DRAFT; independent review pending.

This early checkpoint preserves the literal negative target weight and two
guards, their reflected positive versions, closed-support bounds, exact guard
products and the guarded partition. It uses the existing production
`StripThreePieceCutoffs` API and its imported private scalar helpers.

The draft is deliberately incomplete as a package: smoothness, derivative
bounds and the compact ordinary-phase plateau statements will be added in
the same owner before freezing it for review. No `sorry`, new axiom, native
geometric assumption, inverse premise or workflow change is introduced.

For R >= 64 the entire closed central guard support lies inside the strict
exact-central region. The scalar phase plateau at R >= max(64, 2*S) is
distinct from physical ordinary-collar containment, whose eventual threshold
needs the additional constant margin. The final review will keep this
distinction explicit.

The source is stored only as research; it has not been added to a production
manifest or subjected to Lean elaboration.
