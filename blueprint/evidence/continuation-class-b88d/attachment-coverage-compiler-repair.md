# OriginalMaximalAttachmentCoverage: two reported compiler fixes

Source owner: `/root/claims_audit`. This receipt records a minimal compiler repair for issue #242 / PR #245. No branch or current build source was modified by this agent.

## Exact bindings

- File: `JainFirst/Unconditional/ContinuationLevelClass/OriginalMaximalAttachmentCoverage.lean`.
- Old blob: `04a5a3cdf9964a8f562900c36a693bd55be6528c`.
- Replacement blob: `a940c396aa21de8ddee73849a4681e580605c36f`.
- Hosted source checkpoint: `c476fde6f145a6391cf7a0c48a2c9ebbf11cb671`.
- Reported compiler run: 48548085484, job 149157530811.

The parent agent supplied the live compiler diagnostics: old line 81 treats `hj.symm` as an invalid projection on `hj : j = parent → False`; old line 189 reports an unused `change` tactic. The complete raw log was still being collected when this receipt was written. This note does not claim independent retrieval of that complete log or a successful corrected compilation.

## Exact edits

The private finite append proof changes only

```lean
(hOld parent j hj.symm)
```

to

```lean
(hOld parent j (fun h ↦ hj h.symm))
```

Here `hj : j ≠ parent`, and `hOld parent j` needs `parent ≠ j`. The explicit function takes `h : parent = j`, reverses that equality, and applies the same `hj`. This avoids ambiguous dot resolution on the inequality, while proving exactly the intended old-pair premise.

At the final new-chart exception-inclusion argument, the single line

```lean
      change C'.exceptional ⊆ Z' (Fin.last N)
```

is deleted. The following rewrite by `Fin.lastCases_last` is unchanged. The reported compiler diagnostic says the removed tactic has no effect; the unchanged argument remains the same self-inclusion after the endpoint rewrite.

A complete source-string comparison verifies that these are the only two edits. No declaration input, public theorem type, imported module, selector, original map, signed scale, exception set, terminal chart, pairing argument, or maximality premise changes.

## Mathematical and acceptance scope

The existing proof still derives all old/new compatibility, retains `ν = ρ ∘ κ`, uses the same refined genuine terminal chart, and recovers the old descendant at the exact site on the original packing clock. It introduces no residual-mass, final-regularity, or class-conservation assumption.

This is an owner repair receipt, not independent review or executable acceptance. The corrected file still requires compilation with the repository's strict warnings gate and the exhaustive actual-origin/type/transitive-axiom audit.
