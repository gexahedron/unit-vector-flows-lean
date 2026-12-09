# Paper/native endpoint, count and integral-class convention audit

Reviewer: `claims_audit`, 9 December 2026. Read-only inspection; no theorem source or manuscript was changed.

## Finding

The paper and native API use different names/order for the two longitudinal ends, and the repository already contains explicit matrix adapters for that difference. No mathematical paper correction or downstream sign defect was found in the inspected bridges.

The exact dictionary is:

| Paper convention | Native API |
| --- | --- |
| negative end `x`, at `s = -∞` | `output` |
| positive end `y`, at `s = +∞` | `input` |
| a strip `x → y` | `Strip D y x` |
| row `y`, column `x` | positive end in row, negative end in column |
| end boundary `e_y - e_x` | `chordEndChain input - chordEndChain output` |

This changes endpoint indexing only. It does not reflect the source, reverse a physical strip, negate its integral class, or invert its weight.

## Paper statement and native strip

The paper explicitly says that `x → y` has negative limit `x`, positive limit `y`, and is counted in row `y`, column `x`. Its displayed endpoint boundary is `e_y - e_x`.

`Floer/StripCore.lean` defines `Strip D input output` with `atOutput` at the compactified negative end and `atInput` at the positive end. Its documentation explicitly states this. Thus merely identifying the paper word “source” with the API word “input” would be wrong; the dictionary above is needed.

## Existing count bridges

`Pairwise/NativeCylindricalDiagonalCounts.lean` states this convention difference explicitly. Its generic `nativeIsolatedMatrix` has a negative-end row and a positive-end column. Its `increasingIsolatedMatrix` has a positive-end row and a negative-end column, with the same original `IsolatedStrip positive negative` summation carrier and the same weight. `increasingIsolatedMatrix_eq_transpose` is proved by reflexivity. It also provides `stageIncreasingMatrix_eq_transpose` for the actual `StageCounts` matrix with exactly the same exponent and coefficient, as well as a vanishing equivalence.

`Pairwise/TrineHeightFiniteDifferentialConvention.lean` provides the corresponding actual finite trine count. `nativeHeightNegativeToPositiveFiniteDifferential_apply` displays the original isolated strip carrier and unchanged `nativeModuliWeight`. `nativeHeightNegativeToPositiveFiniteDifferential_eq_transpose` identifies the result with the transpose of the raw native finite-count matrix. The following theorems transfer vanishing and the square-zero condition. This convention module is explicitly imported by `Pairwise/Formalization51.lean`; its description also records that the same oriented weights are used.

These are concrete bridges already in repository source, not a proposed repair to be supplied by the current uniqueness contribution.

## Original integral class boundary

`Pairwise/NativeSelectedStageChainClass.strip_boundary` applies to an actual `Strip D input output` and proves

`PolygonClass.boundary u.polygonClass = chordEndChain input - chordEndChain output`.

The endpoint chains retain each entire transverse chord and both distinct physical labels. The proof uses the actual signed-square class and the original strip's `atInput`/`atOutput` equalities. Applying the same dictionary gives exactly `e_y - e_x`, the paper sign. The accompanying `chain_boundary` telescopes the matching full chord chains in the original negative-to-positive physical order.

`Pairwise/SignedSquareEndpointGauge` makes the full endpoint chain explicit and proves that the positive-length side occurs first in the signed difference. `Floer/NormalizedPolygonClass` separately explains and proves the output reversal correction: input chords occur with positive coefficients and the original forward output chord with a negative coefficient. These are compatible with the same unary dictionary; there is no need to change the relative class when transposing the matrix indexing.

## Relevance and remaining boundary

The current native-limit uniqueness theorem compares designated limits of the original physical configurations and identifies the original ordered broken components and full intermediate chord. It performs no matrix evaluation. Reading its native endpoints through this dictionary preserves the paper's negative-to-positive physical order and leaves the integral class stratum unchanged.

A raw native output-row matrix should still not be identified literally with the paper positive-row matrix without the transpose. This read-only audit verified the existing generic, ordinary-stage and trine adapter statements and class-boundary signs; it does not certify every future caller uses those adapters. No manuscript edit is indicated by the naming difference itself.

## Exact inspected sources

| Source | SHA256 |
| --- | --- |
| `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` | `f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e` |
| `JainFirst/Floer/StripCore.lean` | `02334ef0142cf7d7355080aa10bc31cb69a382b2f0ba86961f65f84803debc56` |
| `JainFirst/Pairwise/NativeCylindricalDiagonalCounts.lean` | `00f3ec842b85cec16110dc8577edea55625856b1c8616f4d26da9e80b2dfa8e4` |
| `JainFirst/Pairwise/TrineHeightFiniteDifferentialConvention.lean` | `4355218f25f94c14f20bd34ae37294b3da81065357745400280be64d5262d64c` |
| `JainFirst/Pairwise/NativeSelectedStageChainClass.lean` | `481f47f7493a37498806de030ee220b5082216c5f4c995f7e3e8bfbdcd729bca` |
| `JainFirst/Pairwise/SignedSquareEndpointGauge.lean` | `4597ad667bc590c7c08d6e7ca47d75bb038cce26866c74052b09a70516165d07` |
| `JainFirst/Floer/NormalizedPolygonClass.lean` | `2880664f3f8518d602dd121fb35b8f976596df66b42d0cf1976a0b4aff5e2cd2` |
| `JainFirst/Pairwise/NativeHeightFiniteVertex.lean` | `b25bddc62b8faf6bb7d9c89910e4028246c3d6626a745d59f21344b075d43359` |
| `JainFirst/Pairwise/Formalization51.lean` | `c7cebe5affcba81d8f515152427659b3e0f8aa8cb588e0a6e09e1ae9a2c4df27` |
