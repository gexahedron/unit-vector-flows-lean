# OriginalPackedPlaneJunctionProbe: f451 composition readback repair

This is an owner source-delta receipt, not executable acceptance.

## Exact bindings

- Repository: `gexahedron/unit-vector-flows-lean`.
- Executed source: `f4519e1c1770ac917fb9a1fc95e304888a32ec63`, tree `53d5dd6a736c443cf6c3a27037273a34166c6483`.
- Run `48648437948`, job `149516920584`, attempt 1, terminal failure.
- Complete compiler diagnostic packet: `94ee1e830fb75ff9dc279c1c0490deeacafeee0d`.
- Raw terminal SHA-256: `cbc6904597272fb3e4a625e95d3e853510a8257a651da5592b59ed30a489f3e6`.
- Owned path: `JainFirst/Unconditional/ContinuationLevelClass/OriginalPackedPlaneJunctionProbe.lean`.
- Before blob: `7e0bf908646993fc081c87b7832690f4e126298e`.
- Replacement blob: `8f9bf077ad12b9a99faf92ac45025bd855d3e91c`.

## Observed error and exact repair

At source line 110, the second quotient in the subtraction equality remains represented as evaluation of a composition:
`((fun n => (P.center child n-P.center parent n)/(P.scale parent n:ℂ)) ∘ σ) n`.
Consequently the existing `rw [← sub_div]` cannot find two syntactically matching denominators.

The complete-file delta inserts exactly one line immediately before that rewrite:

```lean
    dsimp only [Function.comp_apply]
```

It exposes the original center and scale at `σ n`; the existing subtraction rewrite, `congr 1`, and `abel` then operate on the same literal quotient identity. This changes neither the original probe nor the selected clock or the forest.

All three public theorem declarations, all hypotheses and conclusions, and the existing `#guard_msgs` / `#print axioms` blocks remain byte-identical. No import, proof premise, tactic suppression or axiom allowance changed. The whole replacement is the original file with this one insertion.

The failed run has one primary owner rewrite error and two downstream axiom-guard cascades, no warning rows, no strict fresh driver, and no owned audit records. The replacement still requires compilation and the unchanged fresh/audit gates.
