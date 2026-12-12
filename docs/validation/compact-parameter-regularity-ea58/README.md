# One regular tuple for the three compact comparisons

[Source 966e9812b](https://github.com/gexahedron/unit-vector-flows-lean/commit/966e9812bbe01afe7395aadd0c0af4b64594b799) in [PR #366](https://github.com/gexahedron/unit-vector-flows-lean/pull/366) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/7fe57d53e4c6f6d507922029227b5a96c25374b1/blueprint/index.html#compact-comparisons--parameter-regularity) `compact-comparisons--parameter-regularity`.

## Which round trips are required

Fix a graph, the edge and any finite list of proper stages. In particular one may take all stages that omit the edge. For each stage s, [the graph application](../../../JainFirst/Unconditional/RelativeParameterRegularity/CompactSelected.lean) fixes the six directed compact families and their original parameters before selecting the relative tuple. The bases and orders are the ones in the [retract calculation](../../../blueprint/evidence/substantive-simplification-3f702/retracted-endpoint-independent-audit.md).

* U is the selected incoming sphere at end index 1. Its trip uses R_U followed by I_U through the ordinary stage s.
* O is the selected outgoing sphere at end index 0. Its trip uses R_O followed by I_O through the supplied image datum. This argument works for any such middle datum. Its geometric attachment to the ordinary sphere is separate.
* T is the ordinary torus at the stage with the edge inserted. Its trip uses I_W followed by R_W through the selected auxiliary torus at end index 2.

These are the literal selectedCompactRelativeData families. The base chords are complete paths. Each pair of fixed branes, the comparison parameters, the end parameter and the common weight δ remain fixed. The formula requires no variation of a character, cap or coefficient system. It makes no claim about the unused opposite trips.

## Derivative in the original chart

[CompactRegularAt](../../../JainFirst/Unconditional/RelativeParameterRegularity/CompactLocal.lean) keeps the actual native solution at the chart centre, both original embeddings, the retained physical section, its geometric readout and its two Fredholm assertions. The new zero is specified by the original joint homeomorphism with exact parameter, time and map. The tested block fixes the relative parameter and includes the real direction. Its index is the central state index plus one. At neck zero use the chart centred at that solution. The state block is onto there, hence the larger block is onto too.

For positive neck the same section supplies both the zero chart and the surjective full derivative. The local Sard–Smale argument gives a closed nowhere dense exceptional set. [The fibre theorem](../../../JainFirst/Unconditional/RelativeParameterRegularity/CompactResidual.lean) uses the countable cover in the native positive solution space and then intersects over the finite ordered chord pairs. It includes all solutions at every finite nonnegative neck. [The graph specializations](../../../JainFirst/Unconditional/RelativeParameterRegularity/CompactGraph.lean) obtain finiteness and identity regularity at the selected weight from the original end and stage data.

## A point in the prescribed ball

The three requirements concern separate coordinates in copies of the same Hilbert space. Intersect their residual sets in that space and intersect again over the finite list of stages. Choose c in the prescribed open ball after these intersections. Then (c,c,c) lies in the product ball of the same radius by the product norm. This proves existence without any assertion about the intersection of an arbitrary residual subset of a product with its diagonal. The three original families retain their distinct selected parameters. See [claim #362](https://github.com/gexahedron/unit-vector-flows-lean/issues/362).

## Verification

Native run `1797080975101126000` checked 5 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/RelativeParameterRegularity/CompactAudit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 117 declarations, including 87 private ones, and checks 9 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 48978100345, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48978100345/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 7fe57d53e4c6f6d507922029227b5a96c25374b1 \
  --contribution ci/lean/contributions/compact-parameter-regularity-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5800 --fresh
```
