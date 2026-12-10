# Explicit retention of the existing one-end premises

**Source-level verdict: accepted. Fresh compilation and complete elaborated-type review remain pending.**

The review covers `2fcdd80dbfdebfe0c2b3680efbfec4e9767b9087`, sole child of `3407bd78eb57402ce7494bef59ce6c4c443e9353`. The only changed file is `MovingOneEnd.lean`, new blob `be5da29c70be06b99b2a35aa9bf27c4197800a4d`, SHA256 `9506f2af1183cee4de9e228565728c967ff7c01c47c435db6999aafffcaa2345`.

The exact change names four existing anonymous endpoint instances and explicitly includes those names for the following theorem. The original premise types and their source order are preserved:

- `I₀.Boundaryless`
- `I₁.Boundaryless`
- `IsManifold I₀ ∞ N₀`
- `IsManifold I₁ ∞ N₁`

Reversing the four binder-name substitutions and removing the include/comment restores the entire original file. The complete suffix beginning with `theorem exactRelativeMovingOneEnd`, including every statement and proof byte, is unchanged. No other declaration occurs after the include in this section.

The actual b048 warning reported these same four instances as already automatically included. Consequently explicit inclusion retains the existing public assumptions; it does not add an endpoint hypothesis. The pinned Lean v4.36 sources were independently fetched and rehashed: `MutualDef.lean` blob `697b30d7fe1e618413bb486c33a669e158c16983` recognizes `sc.includedVars` when checking unused section variables, and `Parser/Command.lean` blob `0bd0103e583ad5af4f761a6f0e194b847986855b` requires identifiers for `include`. The existing linter remains enabled and no budget or option changes.

All relative data, full chords, reference, coefficients, original weight, signed cap and complete end-certificate conclusion are unchanged. The original nine-case and actual fixed-Hilbert-coordinate state-plus-neck derivative contract is unaffected.

The unchanged `MovingAudit`, blob `6292ca53b6194e1f56ade62f43c40d12f41fc99a`, already enumerates the full actual origin and requires `exactRelativeMovingOneEnd`, with recursive Std3 checking. No manifest, root count or audit expansion is needed.

The complete negative evidence is separately preserved at `effa8f4059a702f1ef1eb3f6581ed480163d2c08`; this review read the already decoded diagnostic rather than duplicating transport. No Lean execution, source edit, workflow trigger or status promotion was performed.
