# Compact AttachmentAtom: exact compiler repair

Status: candidate source repair; independent review and compiler acceptance pending.

## Executed source and complete evidence

- Path: `JainFirst/Unconditional/ContinuationLevelClass/CompactOriginalAttachmentAtom.lean`.
- Executed source: `593331824c7e9e147e3a1a83d5d2e376675f56fd`.
- Repaired source: `b8d1a49e28b1f5373470ca764ed47b02ebb2cf3f`.
- Complete primary diagnostic packet: `86f5e866bbd6125c4010a0fa00f246bf38e0f970`.
- Exact source commit: `5ac71a855ddd951bd5086c196a012c6a08f0daa0`; tree `30e95e5c6103682b13cd3485a0a316d401c53b37`.
- Run `48687933795`, job `149655510984`, attempt `1`.
- Complete raw: 259675 UTF-8 bytes, BOM present, SHA-256 `546ec809fd24b0ad2d00eba3141b561a3b1f6d08ba9523a45531193b2ffd5a1a`.
- The unsplit raw Git identity in the packet is a computed identity; this receipt does not claim that unsplit object was uploaded.

The packet has one failed owner. Its primary error is at line 122: the untyped local `have h := compact_identity_selected_disc_closure ...` leaves the closure's implicit curve `Γ : ℂ → (ℝ × ℝ) × X` unconstrained. The second message says the have type cannot be inferred; the final sorryAx guard failure is a cascade. No other mathematical or warning failure is attributed to this file.

## Exact change

Old:
```lean
    have h := compact_identity_selected_disc_closure (W.datum root.1)
      (K := univ) isCompact_univ (q := L (LInv root.2.val)) top hBrane
```

New:
```lean
    have h : SelectedDiscClosure (hΩ).isNondegenerate (W.datum root.1) IdGraph
        (L (LInv root.2.val)) univ top (if top then L₁ else L₀) (if top then L₁ else L₀) :=
      compact_identity_selected_disc_closure (W.datum root.1)
        (K := univ) isCompact_univ (q := L (LInv root.2.val)) top hBrane
```

The retained certificate is now explicitly typed as the complete `SelectedDiscClosure` proposition, including the existing datum, identity gauge, original root point, full compact carrier, side, and identical original fixed brane on both slots. This prevents the untyped use from attempting to choose one curve before the closure proposition has supplied its universally quantified curve argument.

The certificate still comes from the identical `compact_identity_selected_disc_closure` application. That theorem's exact declaration and proof were read in `CompactOriginalGraphInput.lean`, final blob `89c85976df9a62260d23841615fb520471aaf24f`; its proof introduces Γ and all the original curve conditions. The following original Br.support goal conversion and hRange simplification are unchanged.

## Preservation

A complete reverse substitution reproduces the executed source byte-for-byte. Only this one proof-local declaration is changed. The public theorem statement, all mathematical assumptions, conclusion, imports, declared kinds, and axiom guard remain byte-identical. No parameter, analytic premise, density, original clock, forest/payload, or descendant condition is added or removed. No linter suppression or audit/control change is made.

The revised file has not been compiled by this reviewer. This receipt does not turn the failed incremental run into accepted evidence.
