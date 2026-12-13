# Uniform inversion for the three restored compact equations of v2

[Source 212195692](https://github.com/gexahedron/unit-vector-flows-lean/commit/212195692cf41fdc810391295821d3f5ac22e91d) in [PR #442](https://github.com/gexahedron/unit-vector-flows-lean/pull/442) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/9401e44149a756b65301133cddbd3caa481250dd/blueprint/index.html#compact-homotopies--composition-uniform-inverse) `compact-homotopies--composition-uniform-inverse`.

## Application to the compact identities

The [three rows](../../../JainFirst/Validation/OriginalCompactPaperBasedTrips.lean#L89-L120) use the actual outer, middle and boundary data. The incoming sphere has auxiliary end 2 outside and the ordinary sphere inside. The outgoing sphere has end 0 outside and the Hamiltonian image inside. The torus has the ordinary stage before insertion outside and auxiliary end 1 inside. Their parameter orders are recorded in [the base audit](../../compact-bases-20261213.md).

[The fixed-member test](../../../JainFirst/Validation/OriginalCompactPaperComposition.lean) is an intersection of six conditions, one for each direction. Reordering those six conditions preserves this set. On the two incoming rows the proof identifies the original upper brane itself, including its support. The argument does not transport regularity of a composed homotopy through reversal. [The relative tuple](../../../JainFirst/Validation/OriginalCompactIndexedPrimaryThenRelative.lean#L125-L177) is selected separately on the three correctly ordered rows, after the six fixed members, each of which satisfies the full set of fixed tests.

The [inverse bound](../../../JainFirst/Unconditional/CompactCompositionInverse/Finite.lean#L125-L158) holds for every selected family on those rows. Use the same family as in the frame action. Each element of the retained finite rigid carrier includes the full matching path and the two ordered strips. Regularity of both fixed members and the actual middle spectral gap give the pairwise inverse. Finiteness gives the common bound and threshold, including when a carrier is empty. The only parameter at this composition end is the neck. There is no additional phase or parameter direction in the centre derivative.

This action uses the finite retained carriers in its statement. It supplies no separate proof of compactness or finiteness of the directed continuation counts. Those are needed for the count identities.

## Source history

Quadradot supplied the [original proof in #435](https://github.com/gexahedron/unit-vector-flows-lean/pull/435) at [54bc0aae2](https://github.com/gexahedron/unit-vector-flows-lean/commit/54bc0aae2dfcf3d4f48dc567f31e81716afa0303). The pinned compiler rejected the printer option `pp.width`. The review branch removes that option and matches the four guarded messages to the compiler's line wrapping. All proof terms, exact axiom lists and the all-origin auditor are unchanged.

## Verification

Native run `1797147916123673000` checked 3 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Validation/OriginalCompactPaperCompositionAudit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 74 declarations, including 48 private ones, and checks 8 required public declarations. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49083455761, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49083455761/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 9401e44149a756b65301133cddbd3caa481250dd \
  --contribution ci/lean/contributions/original-compact-paper-composition.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 1 --memory-mib 5000 --fresh
```
