# The correction on a matched chain for a fixed datum

[Source a2a54db65](https://github.com/gexahedron/unit-vector-flows-lean/commit/a2a54db6597e0c38bd463adf8df71bb7ac9be0a0) in [PR #334](https://github.com/gexahedron/unit-vector-flows-lean/pull/334) treats `continuation-maps--fixed-transition-integral`. Compare the [statement at dd9ce1b2f](https://github.com/gexahedron/unit-vector-flows-lean/blob/dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e/blueprint/index.html#continuation-maps--fixed-transition-integral), the [manuscript](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L2085-L2113) and the [implementation](../../../JainFirst/Floer/FixedTransitionLimit.lean).

## Fixed comparison

Use the original continuation datum at the distinguished level and on every member of the sequence. The negative and positive ends of each level have indices `i.castSucc` and `i.succ`. Each inner end has one full path, one Hamiltonian and one clock value. This retains both path and parameter matching. Other levels are autonomous and use constant clocks. Neither stationarity nor a particular number of levels is required. The index and weight hypotheses of the application play no role once these maps and the matched extraction are given.

The definition of `collaredArea` takes the limit of physical full-width area windows plus the signed lower collar, all with the same projection and reference graphs. The proof obtains this limit from the native energy and collar identities. The native input is at positive length. In the native Hamiltonian convention the endpoint value is the end Hamiltonian integral minus the clock times the primitive. The transition adds the line integral of the derivative of the clock times the primitive and subtracts the curvature integral. The [sign comparison](../../../blueprint/evidence/energy-and-ends-20261211/README.md) fixes the relation with the manuscript. The audit checks the zero-clock area and the constant-one endpoint difference. In particular a constant clock kills the line integral alone.

The fixed window has finite measure. The given compact confinement of the physical maps bounds the two continuous integrands there. Pointwise convergence off the finite exceptional set suffices. For the lower edge the exceptional lengths are contained in the finite first projection. This is a separate one-dimensional null-set argument. No convergence of map derivatives across possible concentration points is required. The endpoints telescope, and only the distinguished level contributes transition integrals. The conclusion assumes no equality of energies or labelled classes. It makes no claim about varying necks.

## Verification

Native run `1797036576661963000` checked both owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Floer/FixedTransitionLimitAudit.lean) imports the fresh implementation. Its [transcript](audit.txt) covers all 18 declarations, including 11 private ones. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the manifest, toolchain, input, log and output hashes and checked the origin of both required public heads and of each audited declaration. The [receipt](checked.json) records the digests.

[Linux run 48907209070, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48907209070/attempts/1) tracks the hosted replay. The evidence here uses the completed native checks.

Reproduce at the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e \
  --contribution ci/lean/contributions/fixed-transition-limit-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 7800 --fresh
```
