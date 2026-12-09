# Strip end convention: focused source review

**Verdict: consistent in the inspected published matrix and continuation bridges. No paper correction is indicated.**

The paper's convention is explicit in `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` near the definition of the Floer differential: an arrow `x → y` has negative limit `x`, positive limit `y`, and contributes to row `y`, column `x`.

The native labels deliberately use the opposite argument order. `Floer.Strip` and `ContinuationStrip` put `output` on `chordStart` and `input` on `chordFinish`. `stripParameter_tendsto_atBot` and `stripParameter_tendsto_atTop` identify these edges with negative and positive infinity respectively.

| Physical end | Paper role | Native argument |
|---|---|---|
| Negative infinity / chordStart | Source / matrix column | output |
| Positive infinity / chordFinish | Target / matrix row | input |

## Published ordinary count bridge

`Pairwise/NativeCylindricalDiagonalCounts.lean` defines `nativeIsolatedMatrix negative positive` and `increasingIsolatedMatrix positive negative` using exactly the same `IsolatedStrip positive negative` carrier and exactly the same weight. `increasingIsolatedMatrix_eq_transpose` proves the relation by `rfl`. The existing stage consumer has the corresponding `stageIncreasingMatrix_eq_transpose`, preserving the same strip exponent.

`Pairwise/TrineHeightFiniteDifferentialConvention.lean` makes the same convention explicit for the actual four-chord height count. Its `nativeHeightNegativeToPositiveFiniteDifferential_apply` sums the original native carrier with its original oriented weight. `nativeHeightNegativeToPositiveFiniteDifferential_eq_transpose` again holds by `rfl`. The file is publicly imported by `Pairwise/Formalization51.lean`.

## Published continuation bridge

`Pairwise/VertexSelectedContinuationCount.lean` defines

```lean
abbrev IncreasingContinuationTrajectory (i j : Fin 4) :=
  NativeContinuationTrajectory (D := D) x j i
```

Its `atSource` and `atTarget` theorems identify the actual negative and positive compactified faces. `increasingMaximumContinuationCount` places the sum over this swapped native fibre in row `j`, column `i`, as in the paper. Its selected continuation criterion uses that same matrix. The count is explicitly a selected maximum-column count; unused columns are assigned zero and are not represented as full continuation counts.

`Pairwise/VertexParametricCount.lean` uses the identical swap for ordinary parametric fibres, with `vertexParametricStrip_atSource` and `_atTarget` giving the physical end identities.

## Literal breaking maps used by this action

`Unconditional/ContinuationBreakingPreglue/Main.lean` retains the native order consistently:

- Negative breaking uses `u : Strip P x y` and `w : ContinuationStrip K lower upper input x.val`. In increasing physical order this is `y → x → input`. The glued negative face is `y` and the positive face is `input`.
- Positive breaking uses `w : ContinuationStrip K lower upper x.val output` and `u : Strip P y x`. In increasing physical order this is `output → x → y`. The glued negative face is `output` and the positive face is `y`.

The frame and equation continuity sources retain these exact typed maps. Index transposition at the count consumer requires no reversal of these maps, no sign change in their strip derivative, and no inversion of their coefficient weights.

This review is read-only. Source hashes are bound in the accompanying JSON. It covers the named published adapters and the two breaking maps; fresh Lean acceptance of the new continuity sources remains a separate validation task.
