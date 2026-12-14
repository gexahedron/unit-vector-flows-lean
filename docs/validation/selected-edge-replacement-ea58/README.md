# One edge replacement between ordinary stages

[Source e83829031](https://github.com/gexahedron/unit-vector-flows-lean/commit/e838290311d6e17f0899869f2d6923a873816832) in [PR #517](https://github.com/gexahedron/unit-vector-flows-lean/pull/517) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/11106df75cfd30bd2856b43061472d2fff222ea4/blueprint/index.html#edge-replacement) `edge-replacement`.

## Statement

For the selected ordinary family, `StageExact` says that every vector in the kernel of the weighted count belongs to its image. The carrier consists of all Hamiltonian chords for that stage, with the isolated translation orbits between them. The definition includes the finite enumerations. Proof irrelevance for enumerations and an explicit basis change allow us to compare counts on different carriers.

Fix an edge outside the stage. Use the same graph, incident orders, character, end member, cylindrical parameter and six continuation members throughout. The result requires the selected regularity and compactification data. The [incoming compactification](../../../JainFirst/Pairwise/NativeCylindricalIndexTwoBoundarySelectedGraphCompact.lean) and the [selected transfer](../../../JainFirst/Unconditional/CobordismTransfer/Paper.lean) apply at that same member. The proof needs no square-zero hypothesis.

## From the ordinary sphere to the ordinary torus

The incoming sphere comparison has auxiliary end 2 as its base. The outgoing sphere comparison has auxiliary end 0 as its base. The same ordinary sphere hypothesis supplies both middle spaces. For the outgoing one, transport the upper boundary, identify the isolated orbits and account for the two chord units in the coefficient. For each row the two chain maps and the based homotopy give kernel inclusion on its base.

On the cylindrical side the isolated end orbits correspond to the index-one quotients. The signed character and the normalization units give the same operators up to change of basis. The cylindrical transfer gives the inclusion at auxiliary torus end 1. This is the middle space of the last row, whose base is the ordinary torus. Applying the third retraction and undoing the incoming normalization proves the assertion at the original stage.

## Verification

Native run `1797209864670155000` checked 12 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/SelectedEdgeReplacement/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 807 declarations, including 739 private ones, and checks 19 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49188498174, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49188498174/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 11106df75cfd30bd2856b43061472d2fff222ea4 \
  --contribution ci/lean/contributions/selected-edge-replacement-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
