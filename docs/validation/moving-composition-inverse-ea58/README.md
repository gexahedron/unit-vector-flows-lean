# Uniform inversion for moving compositions at the original weight

[Source 029fe361d](https://github.com/gexahedron/unit-vector-flows-lean/commit/029fe361df216ce617862a103b5c4567e66e2602) in [PR #430](https://github.com/gexahedron/unit-vector-flows-lean/pull/430) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/b346a9d75732abc11a0af92860e61302bfd2910c/blueprint/index.html#continuation-homotopies--composition-uniform-inverse) `continuation-homotopies--composition-uniform-inverse`.

## Equation and quantifiers

In [the v2 long strip argument](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1254-L1412), composition keeps the neck fixed. The two comparison strips have distinguished positions in their respective windows. There is no translation to divide out. The [theorem](../../../JainFirst/Unconditional/MovingCompositionInverse/Application.lean) treats an arbitrary proper stage, including the empty stage, and either order of the chosen moving members. The relative pair may be any fixed pair, in particular the pair selected simultaneously by [parameter regularity](../../../JainFirst/Unconditional/RelativeParameterRegularity/Selected.lean).

Take the [frames already chosen](../../../JainFirst/Unconditional/MovingCompositionFrames/Values.lean#L143) in the frame and error estimates. The theorem quantifies over every such selection, so one can supply precisely this one, with its own start lengths, trace planes and original tubes. The [rigid carrier](../../../JainFirst/Unconditional/FixedContinuationFiniteness/Pairs.lean#L144) keeps all three complete chords and both original solutions. Its finiteness follows from the original packet, retained regularity and compactness. No finiteness of arbitrary sets of maps is postulated.

## The two exterior operators

The [rigid component](../../../JainFirst/Unconditional/MovingCompositionInverse/Component.lean) retains its given index zero. A second chart at the same physical solution supplies the Fredholm test for every signed slope in $[-\delta,\delta]$. [Chart comparison](../../../JainFirst/Unconditional/MovingCompositionInverse/Transfer.lean) carries Fredholmness back to the chosen chart. Surjectivity there and the index at the original weight give directional isomorphisms. Both signed ends use the spectra and decay rates of that same packet.

The translated members use the selected Hilbert parameters shifted by the prescribed multiple of the relative pair. [Variation of the derivative](../../../JainFirst/Unconditional/MovingCompositionInverse/Shift.lean) tends uniformly to zero on the two exterior patches. It is measured in the actual frame using the bounded clocks. [The models](../../../JainFirst/Unconditional/MovingCompositionInverse/Pieces.lean) also include the error in the logarithmic derivative of the smooth weight. Their uncut coordinate changes identify both trace planes.

## The middle operator

The [matched chord](../../../JainFirst/Unconditional/MovingCompositionInverse/Spectrum.lean) uses the outgoing test in one direction and the incoming test in the other. The Hamiltonian of this datum vanishes. The full time-dependent complex structure remains in the stationary operator. [Inversion](../../../JainFirst/Unconditional/MovingCompositionInverse/Stationary.lean) uses the original spectral window.

The cylindrical target need not be compact. [The selected chart](../../../JainFirst/Unconditional/MovingCompositionInverse/Chosen.lean) comes from the actual splice formula. The two translated tails give uniform decay of the coordinate value and first derivative on $|s|<7T/16$. At every limiting feature the pushed compact frame [still has the actual tangent space as its image](../../../JainFirst/Unconditional/MovingCompositionInverse/Differential.lean). A compact subset in this chart then controls the fibre changes of coordinates in both directions. The relative perturbation vanishes identically on this patch for large $T$. [The pointwise estimate](../../../JainFirst/Unconditional/MovingCompositionInverse/Pointwise.lean) includes the zeroth order term arising from the derivative of the inverse frame at a preglue with nonzero residual.

## Two-sided conclusion

[Assembly](../../../JainFirst/Unconditional/MovingCompositionInverse/Pair.lean) uses the forward and reverse cutoff estimates of [the three-patch inverse](../../../JainFirst/Unconditional/CompactCompositionInverse/Models.lean). The resulting continuous linear equivalence has forward map exactly the Fréchet derivative at zero of the original section, from its weighted state space to its $L^4$ target. Both compositions with its inverse are identities. The bound is in the original norm. A finite common upper bound and a common threshold exist even for an empty carrier, and the threshold can be required to exceed any prescribed starting length. This closes the linear estimate. Coverage by the corresponding correction curve remains a separate action.

## Verification

Native run `1797130084812977000` checked 33 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/MovingCompositionInverse/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 2366 declarations, including 2022 private ones, and checks 72 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49058263402, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49058263402/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base b346a9d75732abc11a0af92860e61302bfd2910c \
  --contribution ci/lean/contributions/moving-composition-inverse-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5800 --fresh
```
