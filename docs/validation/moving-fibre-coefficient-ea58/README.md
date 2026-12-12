# Uniform first-jet matrix for moving relative homotopies

[Source cb04a7a97](https://github.com/gexahedron/unit-vector-flows-lean/commit/cb04a7a9713c03bd16b692bde923864fb0743391) in [PR #367](https://github.com/gexahedron/unit-vector-flows-lean/pull/367) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/7fe57d53e4c6f6d507922029227b5a96c25374b1/blueprint/index.html#moving-homotopy--fibre-coefficient) `moving-homotopy--fibre-coefficient`.

## Statement and background

[The estimate](../../../JainFirst/Unconditional/HomotopyFibreCoefficient/Moving.lean) is the pointwise two-value inequality in the [manuscript](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1122). Fix both admissible comparison families on the same datum, their selected parameters, the relative pair c, the orientation and the moving window. The conclusion holds at every c, so the one chosen by [#363](https://github.com/gexahedron/unit-vector-flows-lean/pull/363) can be kept literally. The symbols use translatedData and the original relative planar shear. The target inclusion, normalization and physical Hamiltonian vector field are the ones in the [moving section](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionMovingCoefficients.lean).

A jet consists of the feature and its source differential. Allow every jet in the prescribed compact coordinate set in the open tube domain. In a finite-dimensional chart the feature and a closed derivative ball supply this compactness. The feature clock at the evaluation point has longitudinal value zero because the free real coordinate s stores the origin. A local chart at s reads the horizontal source as s plus the first local coordinate, with the original transverse time. The derivative of the local coordinate is unchanged. The theorem quantifies over all such s. The hypothesis on the domain is the original smooth tube radius for all these jets. It includes injectivity of the vertical readout and the ambient normalization domain. Constructing frames or solving the strip equation is unnecessary here.

## The full matrix

[The radial identity](../../../JainFirst/Unconditional/HomotopyFibreCoefficient/Radial.lean) integrates the fibre differential of the original zeroth term b on the segment from zero to the value v. The displacement v includes the real increment. Thus the product of the radial column with v is b(v) − b(0), including the derivative of an offset when the centre has a nonzero residual. [The weighted identity](../../../JainFirst/Unconditional/HomotopyFibreCoefficient/Transfer.lean) includes the longitudinal identity column, the actual transverse symbol, the radial column and the original centre term. It allows any scalar weight, in particular exp(δ|s|) at the retained δ.

On the compact set the first fibre derivatives of the principal symbol and of the vertical differential of b are bounded. The mean-value inequality on the closed ball, applied also at the scaled values tv and tw, bounds the difference of the integrated columns. The product norm then bounds the operator norm of the matrix difference independently of the size of the first jet. Composition is the restriction to zero increments. No all-neck integrability of the weighted increment is used.

## Why the bound holds on the unbounded strip

[Bounded representatives](../../../JainFirst/Unconditional/HomotopyFibreCoefficient/Profiles.lean) replace (T,s) locally by (S,z), with 0 ≤ S ≤ 8 and |z| ≤ 11. Each of T, s, s+T and s−T either agrees with its representative or lies sufficiently far on the same constant tail. This covers source displacements and real increments of size at most one. The gate is unchanged and the actual scale at T+σ is the scale at S+σ times exp(S−T). This last factor lies in [0,1]. It gives a compact segment in the original Hilbert space for the estimate. The [conclusion](../../../JainFirst/Unconditional/HomotopyFibreCoefficient/AllNecks.lean) is for the original c itself.

On these neighbourhoods the [two Hamiltonians](../../../JainFirst/Unconditional/HomotopyFibreCoefficient/MovingProfiles.lean) agree as functions on the target. Both moving members use the original autonomous complex structure. The [relative shear](../../../JainFirst/Unconditional/HomotopyFibreCoefficient/MovingReadout.lean) agrees on a neighbourhood in the feature space, including its reference clock. Thus its two horizontal derivatives and its vertical differential agree. The joint coefficient formulas give the same physical symbols. The radius is half the smaller of one and the original tube radius, which leaves an open neighbourhood at each point of the closed displacement ball. Equality of the vertical derivatives follows on that whole ball. This establishes the required norm bound for the original parameters. [Claim #365](https://github.com/gexahedron/unit-vector-flows-lean/issues/365) also tracks the compact action separately.

## Verification

Native run `1797082122076992000` checked 14 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/HomotopyFibreCoefficient/MovingAudit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 184 declarations, including 123 private ones, and checks 46 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 48979913084, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48979913084/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 7fe57d53e4c6f6d507922029227b5a96c25374b1 \
  --contribution ci/lean/contributions/moving-fibre-coefficient-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5800 --fresh
```
