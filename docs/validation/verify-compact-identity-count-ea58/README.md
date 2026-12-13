# The identity count at zero neck length

[Source 186b57f20](https://github.com/gexahedron/unit-vector-flows-lean/commit/186b57f20488c53f0065e9879418e73118089d6a) in [PR #460](https://github.com/gexahedron/unit-vector-flows-lean/pull/460) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/ab1c70234e30da347749d419501934d4692b9ce8/blueprint/index.html#compact-comparisons--identity-face-count) `compact-comparisons--identity-face-count`.

## Application to v2

[Quadradot’s proof in #458](https://github.com/gexahedron/unit-vector-flows-lean/pull/458) supplies the three roots and their independent auditor. The [three proof-line changes](https://github.com/gexahedron/unit-vector-flows-lean/compare/0aaf3904256790d03689f4302e1ccbd9cf24e25c...186b57f20488c53f0065e9879418e73118089d6a) apply the stationary-class lemma to its chord and reduce the coercion of the unit to the coefficient field in each sum. The mathematical statements, manifest and auditor are unchanged.

The [selected application](../../../JainFirst/Validation/OriginalCompactIdentityFaceEnumeration.lean#L279-L335) evaluates the zero-length equation of each [based round trip](../../compact-bases-20261213.md) at the corresponding coordinate of the same relative tuple. These are RW followed by IW at auxiliary sphere end 2, RO followed by IO at auxiliary sphere end 0, and IU followed by RU on the ordinary torus. It uses the original six fixed members, the endpoint spectra and rates, ordinary stage regularity and the same positive weight. The [regularity theorem](../../../JainFirst/Unconditional/RelativeIdentityRegularity/CompactGraph.lean) applies on each of these three carriers.

## Which solutions are counted

[The finite set for an entry](../../../JainFirst/Validation/OriginalCompactIdentityFaceEnumeration.lean#L94-L127) consists of all native strips of state index zero with the prescribed complete input and output paths. The index fixes the length at zero. [Index comparison](../../../JainFirst/Validation/OriginalCompactRelativeMatchedIndex.lean) identifies any other retained readout at the same paths and signed class with this index, including the readout in the regular chart.

[The converse](../../../JainFirst/Validation/OriginalCompactIdentityFaceConverse.lean#L144-L214) uses the autonomous equation at length zero. Small translates of a solution are solutions in the same fibre. Surjectivity and state index zero isolate the zero in its native chart, so all nearby translates coincide. The solution is stationary and its two complete chord paths agree. [The diagonal construction](../../../JainFirst/Validation/OriginalCompactIdentityFaceDiagonal.lean#L158-L208) gives the stationary solution on each chord and verifies index zero, the zero labelled class and unit weight.

Agreement of the native maps implies equality of the solutions, so there is exactly one solution on each diagonal and none elsewhere. The same finite sets give the ordinary weighted sum and the sum after applying any one common chord gauge at both ends. In particular this covers the installed character and the chosen reference caps.

## Verification

Native run `1797157861269753000` checked 4 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Validation/OriginalCompactIdentityFaceEnumerationAudit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 86 declarations, including 63 private ones, and checks 5 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49098694658, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49098694658/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base ab1c70234e30da347749d419501934d4692b9ce8 \
  --contribution ci/lean/contributions/compact-identity-face-count-native-enumeration.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 1 --memory-mib 4700 --fresh
```
