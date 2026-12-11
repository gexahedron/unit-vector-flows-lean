# Source-bound propagation repair: reserved lambda token in selector names

Owner: claims_audit. This is a proof-local parser repair propagated from an observed compiler error; it changes no public proposition, assumption, source clock, or axiom guard.

## Observed diagnostic

The complete source-bound packet 3fd72d6ae94271a5521442b4879e68a5e52baf88 binds failed source483a7aae3751bad7677478d25c27ea33727b5776, run48634779642/job149468075060/attempt1. Its OriginalInternalDiscJunctionProbe block reports the actual primary error at source232:8: unexpected token lambda (λ), expected command. The ordinary token λ is reserved syntax and cannot serve as an unescaped let-variable name.

## Exact repaired copies

| Source | Before | After | Status in failed run |
| --- | --- | --- | --- |
| OriginalPackedPlaneJunctionProbe.lean | 1a10eb6e0a26ea8f43b4e6f1f20f94091f6f93aa | c194624d536823e6c51d0a2ad27ee2cbb153a1a5 | Active24 source; downstream build blocked by the native neck failure |
| OriginalRootPlaneJunction.lean | a87f055404b434c3fe71418d7bd3f12a2fb1aa59 | 6fb62018d9d55b204ba5037c3e02836f99354bc9 | Separate uncompiled root draft |
| OriginalRootBoundaryProbeLimit.lean | 9abb0493c884631bd13f99a599d500dbad936aec | 35937ac1ade51c8fecd1c8cb21f2a9e4520dc95e | Separate uncompiled root draft |

All source paths lie under JainFirst/Unconditional/ContinuationLevelClass. The active24 copy contains the identical reserved let binder at lines202 and210. This note does not claim that its blocked downstream module emitted a separate diagnostic.

Each entire file changes only by replacing the proof-local selector identifier λ with nextSel and its proof name hλ with hnextSel. There are respectively12,12,17 occurrences. No nextSel identifier existed beforehand. Replacing nextSel back by λ reproduces each entire original file byte-for-byte.

Every public theorem statement and axiom guard is unchanged. All composed selectors are identical expressions up to bound-variable names; the order of original source selection is unchanged. No library definition or audit mechanism is modified.

Only the first source belongs to the active24 compile scope. The other two remain evidence-only drafts for later root-level work. Independent source review and strict compilation are still required; no branch was changed by the owner.
