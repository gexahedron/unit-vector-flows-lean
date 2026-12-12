# Local limits for the three compact relative comparisons

[Source a3d433480](https://github.com/gexahedron/unit-vector-flows-lean/commit/a3d433480be70e0a30205034522213d039c4a34f) in [PR #373](https://github.com/gexahedron/unit-vector-flows-lean/pull/373) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/557aac3df708aaa58fa2e8672421cda763e1af7a/blueprint/index.html#compact-comparisons--parameter-equation-passage) `compact-comparisons--parameter-equation-passage`.

## Statement on the original strips

[The graph theorem](../../../JainFirst/Unconditional/CompactHomotopyEquationPassage/Graph.lean) fixes the graph, incidence labels, replaced edge and a stage omitting that edge. It uses precisely the six directed members and the one tuple of [the relative parameter selection](../../../JainFirst/Unconditional/RelativeParameterRegularity/CompactSelected.lean). The ordered bases are the incoming auxiliary sphere, the outgoing auxiliary sphere and the ordinary torus after insertion. The corresponding middle data are the ordinary stage, the supplied image datum and the auxiliary torus. The trace brane of the outgoing sphere is kept. Identification of the supplied image with the physical outgoing datum is a separate argument.

Expand [AllPassages](../../../JainFirst/Unconditional/CompactHomotopyEquationPassage/Application.lean). For every nonnegative neck sequence, the strips have their original coefficients and both original branes. The full endpoint paths may even vary with the sequence. No new parameter, weight, cap or coefficient character is chosen. The theorem applies in particular with the already selected tuple, paths, weight and caps. The same positive concentration threshold works for all three problems.

## Coefficients in a shifted source

Write T for the neck and s for the translation. [Canonical](../../../JainFirst/Unconditional/CompactHomotopyEquationPassage/Canonical.lean) specifies the limiting equation separately from the analytic convergence. Every identification is of both the target Hamiltonian function and the complex structure.

* If the neck and shift have finite limits, the actual family freezes at that neck with the limiting source translation. At shift zero the translation is the identity.
* If s + T tends to minus infinity or s − T tends to plus infinity, the limit is the original based strip datum.
* At infinite neck, a finite limit of s + T or s − T gives the selected forward or reverse member with exactly that offset. On each fixed compact set the relative perturbation vanishes eventually.
* If s + T tends to plus infinity and s − T to minus infinity, the middle datum survives. The absolute shift need not converge. Pass to a subsequence in the extended real line. At a finite limit the smooth amplitude tends to zero. At either infinity the central perturbation disappears from every fixed compact set.

In all cases agreement with a smooth family is eventual on each compact set. Both the varying family coordinate and the residual source offset tend to finite limits. The proof uses the original perturbation at every finite neck.

## Analytic passage

[Concentration](../../../JainFirst/Unconditional/CompactHomotopyEquationPassage/Concentration.lean) uses the translated physical density. Take half the common small-energy threshold. Each exceptional point eventually costs at least that amount at every fixed positive radius. The number of points times this threshold is bounded by the energy bound. Away from the finite set each point has a ball with eventual mass below the threshold. On smaller balls one obtains the physical derivative estimate, then uniform convergence on compact subsets.

Lift a strip w to the graph with coordinates ((a,0), z + (b,0), w(z)), where a is the family coordinate and b is the source offset. The first coordinate has zero derivative, the second has derivative the identity. [The lifted equation](../../../JainFirst/Unconditional/CompactHomotopyEquationPassage/Lift.lean) is equivalent to the original translated equation. On bounded source windows the graphs have compact image bounds and uniform derivative bounds. The two boundary labels are the products of the real parameter line, the appropriate source edge and the given brane. Smooth convergence up to these labels applies on each window after discarding a finite initial segment.

Projecting to the physical target gives [NativeLimit](../../../JainFirst/Unconditional/CompactHomotopyEquationPassage/Passage.lean). The same subsequence, exceptional set and limiting map work for every chart and every order of differentiation within the closed strip. First derivatives give the equation on the interior. Closedness gives both original boundary labels. This action concerns local limits only. Selection of ordered levels, global energy and index matching remain separate.

## Verification

Native run `1797085877578901000` checked 20 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/CompactHomotopyEquationPassage/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 265 declarations, including 212 private ones, and checks 45 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 48985942169, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48985942169/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 557aac3df708aaa58fa2e8672421cda763e1af7a \
  --contribution ci/lean/contributions/compact-equation-passage-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5800 --fresh
```
