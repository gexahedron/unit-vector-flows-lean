# The energy correction on the same matched compact levels

[Source 91aa4ac38](https://github.com/gexahedron/unit-vector-flows-lean/commit/91aa4ac38586b717b655a74ca6b2e6367d5b50c9) in [PR #464](https://github.com/gexahedron/unit-vector-flows-lean/pull/464) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/3702f08ef461076ac6c04a93035ea185c502d32e/blueprint/index.html#compact-comparisons--compact-transition-integral) `compact-comparisons--compact-transition-integral`.

## Application to the three compact comparisons

[Quadradot’s #461](https://github.com/gexahedron/unit-vector-flows-lean/pull/461) supplied the four roots, the action manifest and the exhaustive auditor. The [compilation fixes](https://github.com/gexahedron/unit-vector-flows-lean/compare/d8793ad448fc42ca37e0e37743f4503abf5ed362...91aa4ac38586b717b655a74ca6b2e6367d5b50c9) unfold composition on the actual subsequence, make the section variables explicit, disambiguate the occupied tag and prove the rank inequalities in the finite order. Evaluating the zero primitive directly in the infinite case keeps the two files from generating a duplicate equation. The original auditor is unchanged.

The [ordered compact extraction](../../../JainFirst/Unconditional/CompactRelativeLevels/Paper.lean) uses the triples `RW IW bt' bt c.1`, `RO IO bo bo' c.2.1` and `IU RU bu' bu c.2.2` at the incoming auxiliary sphere, outgoing auxiliary sphere and ordinary torus. The [profiles](../../../JainFirst/Unconditional/CompactRelativeLevels/Ordered.lean) are on the full compact target. Specialize the two limit theorems with these arguments in order, the given branes and the very same extraction. The variable `P` permits the additional autonomous levels from that extraction. Its rank equivalence enumerates every occupied tag exactly once. The hypotheses on completed levels are precisely their native data, equality to the extracted transition profiles away from the finite exceptional sets, matching of adjacent full chord paths and eventual agreement of the two outer paths with the source.

## Accounting for energy and area

The [balance identity](../../../JainFirst/Validation/OriginalCompactMatchedCorrectionLimits.lean) computes energy minus the actual limiting integral of symplectic area on full-width windows. For these fixed branes the correction is the input Hamiltonian integral minus the output Hamiltonian integral minus integrated curvature. The two endpoint integrals at each internal break cancel because the matched paths and their Hamiltonians agree. In particular an escaping autonomous level can have a nonzero endpoint contribution even though its curvature is zero.

At [finite length](../../../JainFirst/Validation/OriginalCompactFiniteHeldSignedTransition.lean), including length zero, the entire convergent subsequence has a common bounded transition window. At [infinite length](../../../JainFirst/Validation/OriginalCompactInfiniteHeldSignedTransition.lean) each translated member is read on its own window, at −T for the forward member and +T for the reverse. The [remaining term](../../../JainFirst/Validation/OriginalCompactSelectedSignedCurvature.lean) tends to zero by the relative scale and the fixed direction’s integral bound. Autonomous levels between the two transitions carry the intermediate datum. Exterior autonomous levels carry the base datum. No adjacency of the two transitions is required.

This proves the correction limit before excluding concentration or comparing sequence classes. It makes no index restriction, hence covers both required source indices. The fixed cap and character choices are unchanged and do not enter this scalar equality.

## Verification

Native run `1797159516639049000` checked 5 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Validation/OriginalCompactMatchedCorrectionLimitsAudit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 53 declarations, including 28 private ones, and checks 16 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49101183677, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49101183677/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 3702f08ef461076ac6c04a93035ea185c502d32e \
  --contribution ci/lean/contributions/compact-transition-integral-matched-correction.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 1 --memory-mib 4800 --fresh
```
