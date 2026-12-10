# Independent review of the three elaboration repairs

**PASS for source mathematics and preservation of the intended contracts.**
Reviewed commit: `ffe34ddd0358824faa5e1cddf8ce57f3bc08761e`, tree
`e147cd9685b6f78755458e4a0cbd5b6d9b29b68f`. The comparison source is
`9e20abac59be5891d00716bf1d2160f026786f0c`. This review invokes no Lean compiler
and does not claim that the new source has a successful fresh run.

| File | Reviewed SHA-256 |
| --- | --- |
| PhaseAttachment.lean | `ef384a7962f19933e8eb9541a7eb14a90310af7248ea1dd134aced5bd12508d3` |
| PhaseColumn.lean | `fa97eb2fdae47dc9c25e059dc6c022aff0570c7471909bdf209407777abf8fae` |
| PlateauData.lean | `f0affa418aaaaf7ad40e2429a6657da9e3fc67ba6dde8069fe959a99f84de4ff` |

## Product-model spelling

The entire `PhaseAttachment` diff is exactly eight replacements of `IP.prod`
by `ModelWithCorners.prod IP`. Here the unchanged local notation `IP` denotes
`𝓘(ℝ, ℝ × ℝ)`. The pinned mathlib definition `ModelWithCorners.prod` takes the
first model and then the second model, and constructs precisely their product
model. The explicit application therefore preserves the intended source and
target models of every `PartialDiffeomorph`, including its usual product model
type tags. No chart, domain, tube radius, map, variable, hypothesis, or
quantifier is changed.

Some theorem statements change their textual spelling. They are not described
as byte-for-byte unchanged. The former spelling failed name resolution as
`«IP».prod`; the repair makes its intended product-model application explicit.
The proof bodies and all remaining source bytes are unchanged.

## Nonnegativity in the patched-column estimate

The entire `PhaseColumn` diff replaces one generic `(norm_nonneg _)` argument
by `ContinuousLinearMap.opNorm_nonneg (b.sourceMap 0 4)`. The pinned library
theorem states `0 ≤ ‖f‖` for the actual continuous-linear-map operator norm.
This is exactly the nonnegative factor required by the existing `mul_le_mul`
step. The source map, operator norm, comparison bound, patched column, and
definition bodies are unchanged. Every public statement is byte-identical.

## Revealing the collar inequalities

The entire `PlateauData` diff adds these two proof steps, one in each private
window-covering lemma:

```lean
change s ≤ -(start / 2) + 1 at hs
change start / 2 - 1 ≤ s at hs
```

They expose the defining membership predicates of `Iic` and `Ici` to the
existing arithmetic tactic. With the unchanged choices
`R = max start (-2*s)` and `R = max start (2*s)`, respectively, they imply the
same upper bounds `R ≤ -2*s+2` and `R ≤ 2*s+2`. The resulting splice windows,
closed endpoints, same stored threshold, original preglue, and whole-target
data equalities are untouched. All four public statements and both private
lemma statements are byte-identical.

## Actual historical diagnostic and scope

The preceding unchanged-wrapper run `1796875143252808334`, at source `9e20abac`,
finished with exit code 1 after 135.90850687026978 seconds. Its complete log
has SHA-256 `2947670e7a271798304779dfbc8c42cc2b90564ce1407e49b46f8b81f922ac98`.
It reports successful incremental builds of the twelve missing unchanged
project parents and of `PhaseBound` and `PhaseFinite`, followed by failures in
the three files reviewed here. No strict-results or fresh audit transcript was
produced. The original plan, summary, and complete log are retained verbatim
in `historical-run-9e20-1796875143252808334/`.

The fixes introduce no new mathematical assumption and indicate no manuscript
change. The audit source and contribution manifest are unchanged: eight
implementation origins, 46 required public heads, and four definition bodies.
Generated-helper counts still require the final complete fresh audit log.
The read-only evidence verifier has been updated to the three reviewed hashes;
successful final executable verification remains pending. The full native
sliced-inverse action remains Open.
