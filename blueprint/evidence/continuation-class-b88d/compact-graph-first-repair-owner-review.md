# Owner receipt: compact identity-graph first compiler repair

## Exact failed execution and replacement

- Repository: `gexahedron/unit-vector-flows-lean`.
- Failed source commit: `788e01182fa038916f563af9a0a753e4ee7c67e3`.
- Run/job: `48679212120 / 149625271046`, attempt 1.
- Complete source-bound diagnostic packet: `d4ff6678b789d6359a72876dfed565fe8d2891a2`.
- Full raw SHA256 recorded by that packet: `3605693eb792b41cefa64be0a94afda265c6094929fee1f88ed0e2236293380f`.
- Owned module: `JainFirst/Unconditional/ContinuationLevelClass/CompactOriginalGraphInput.lean`.
- Old source blob: `ac8e4c161556c6d62b06c781a9f2e45b0a6e3066`.
- Repaired source blob: **`9ea3aeb982fe170929c5f44ded4d8456a709737f`**.
- Repaired source SHA256: `3e2926e3bf6e8b0949379192d2d4b0358ad4d78ff8bb7ce2a48de94a65c89372`.

This is a minimal source repair proposed against the complete failed compiler context, not a fresh-pass claim. No branch, source checkout, audit, manifest, or gate was modified by the owner.

## Exact changes

1. Eleven occurrences of the notation-qualified token `hΩ.isNondegenerate` become `(hΩ).isNondegenerate`, and the sole `hΩ.isClosed` becomes `(hΩ).isClosed`. The local notation denotes the existing actual sphere-product symplectic-form proof. Parentheses make the notation expand before field projection instead of asking Lean to resolve the nonexistent qualified identifier `«hΩ».isNondegenerate`.

2. At the actual graph boundary trace, replace
   `rw [graphProductLabel_range,hRange]`
   by:
   ```lean
   rw [graphProductLabel_range]
   change Γ z ∈ {q' : R2 | q'.2 = q.2} ×ˢ Br.support
   rw [hRange]
   ```
   The complete compiler target already has `range Br.embedding`; `hRange` is stated as `Br.support = B`. The explicit definitional `change` exposes the brane support before applying precisely that supplied equality. The physical graph trace, source equality, and subsequent terminal-disc constructor are unchanged.

The existing accepted compact source `BoundaryNeckBypassCompactOrderedZero.lean`, blob `00572796da09c24ef44ad2f0b4ff0d81d655fdf6`, was read directly. It uses both the parenthesized `(hΩ).isNondegenerate` notation and the exact `graphProductLabel_range` followed by `change _ ×ˢ Br.support = _` / `rw [hRange]` pattern. Thus the repairs use established actual compact interfaces rather than new geometry or a stronger brane assumption.

## Verification of the bounded delta

A complete-file reverse substitution recovers the old source exactly. The complete declaration name/kind/visibility list is unchanged: five public theorems and one private helper. All five public source headers are identical after normalizing only the symplectic-notation parentheses. All five Std3 axiom guards are byte-identical.

Public header bytes intentionally change at those notation projections, correcting previously unresolved expressions. The intended propositions, original data, selected clocks, exact labels, graph windows, density/PDE premises, and terminal-disc output are preserved. No new assumption, namespace-wide workaround, axiom, `sorry`, guard suppression, or optional proof replacement is introduced.

The additional unknown declarations and `sorryAx` guards in the failed log are dependent failures following the unresolved graph input and closure proof. They are left for the next ordinary strict compiler pass to assess after this minimal repair.

## Acceptance boundary

Independent source review and another standard strict build remain required. The failed execution did not reach fresh acceptance, and this immutable source blob alone is not evidence of compilation.
