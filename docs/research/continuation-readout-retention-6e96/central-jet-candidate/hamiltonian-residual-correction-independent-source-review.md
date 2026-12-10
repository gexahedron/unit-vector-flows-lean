# Independent source review: Hamiltonian residual correction

**Result: PASS for the inspected mathematical statement, source delta, and pinned API. UNCOMPILED: no Lean execution or kernel acceptance is claimed.**

## Exact source

- Research commit: `faa997857d1ffc7dbd907a4aa8b23eec1db29d0f`.
- Logical module: `JainFirst.Analysis.SpatialChartHamiltonianResidualCorrection`.
- Repository research path: `docs/research/continuation-readout-retention-6e96/central-jet-candidate/JainFirst/Analysis/SpatialChartHamiltonianResidualCorrection.lean`.
- SHA256: `9bf722dba2a4f24aaa0a551b9a096692b1f29944ae1a29b03b3f7182c980ba66`.
- Git blob: `38836a04a2686dfeab733344501dc6b5033646ba`.
- Exact reviewed size: 3,771 UTF-8 bytes, 79 lines, one explicit theorem.

The source was read directly from the immutable public commit and hashed. This reviewer did not author or alter it. The two local/full central-jet companion modules are outside this review and are being reviewed separately.

## Dependency binding

The original project definitions and helper proofs were inspected at research baseline `feb57f942cde3a9e2825a4074706e3d4eaa96a40`. Their bytes also match the corresponding files in the current `823065e09d10b0251c770b0f399ce9424fd15f50` source checkout.

| Logical source | SHA256 | Role |
|---|---|---|
| `JainFirst/Analysis/SpatialChartHamiltonianDifferential.lean` | `35e5d77f213697122a7cd1321b1ae328962ba94535e34b595948000220f40a08` | Actual perturbed residual and original theorem at a zero |
| `JainFirst/Analysis/SpatialChartMixedDifferential.lean` | `2ae109d69729a7a5f11b2c81e2dab132cf418e89ddfd7ab235718adf99cb45e1` | Actual base/fibre derivatives and equality of mixed derivatives |
| `JainFirst/Analysis/SpatialChartCRDifferential.lean` | `206286d966ce0c2d13f3767863a75a57092700d0a6757c401b287662c4f23b12` | Public import chain for the chart calculus |
| `Mathlib/Analysis/Calculus/FDeriv/CompCLM.lean` | `b10c028ec8c0f4372cedb132de640d86e6db1f433247a3df4a509cf7ba27707e` | Exact continuous-linear-map application product rule |

The inspected Mathlib source belongs to pinned revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. This is source/API checking, not proof that this new theorem has elaborated.

## Mathematical contract

Fix the base point `z` and write `R(y)` for the existing `spatialChartPerturbedCRResidual Φ A X ds dt z y`. Its actual definition is the base derivative in direction `ds`, plus `A z (Φ (z,y))` applied to the base derivative in direction `dt` minus `X z (Φ (z,y))`. The candidate differentiates the actual function `y ↦ H (z,y) (R(y))` at the original point `x` and in the original direction `v`.

The general product rule is

```text
D_y(H(z,y) R(y)) at x, applied to v
  = H(z,x) (D_y R at x, applied to v)
    + (D_y H(z,y) at x, applied to v) (R(x)).
```

The candidate retains the second summand exactly. It is the derivative of the output reader applied to the unchanged residual at `(z,x)`. It is not a derivative of a substitute residual, a different chart, or a recentered state.

The displayed first summand expands the residual derivative into the following four terms before application of `H(z,x)`:

1. The state derivative of `A z`, evaluated on the actual fibre derivative of `Φ`, then applied to the original `dt` residual.
2. Minus `A z (Φ (z,x))` applied to the state derivative of `X z` on the same fibre derivative of `Φ`.
3. The base derivative, in direction `ds`, of the actual fibre Jacobian, evaluated on `v`.
4. `A z (Φ (z,x))` applied to the corresponding mixed derivative in direction `dt`, evaluated on `v`.

The Hamiltonian sign, direction order, and evaluation points agree with direct differentiation of the existing residual. Both mixed terms are present. Replacing the fibre derivative of the base Jacobian by the base derivative of the fibre Jacobian uses the existing `chart_mixed_fderiv_eq` theorem under exactly the stated `ContDiffAt ℝ 2` assumption.

## Hypotheses and scope

The four analytic premises are unchanged from the original theorem: second differentiability of the full chart at `(z,x)`, differentiability of the state slice of `A z` at the represented point, differentiability of the state slice of `X z` there, and differentiability of the fibre slice of `H` at `x`. The original premise asserting that the residual vanishes is removed.

The base point is held fixed throughout the differentiation. No differentiation in the base dependence of `A`, `X`, or `H` is claimed, so no missing base-smoothness premise is needed. The theorem is valid for arbitrary `x` and arbitrary direction `v` in the stated normed spaces; it introduces no finite-dimensionality, invertibility, norm bound, smallness, or global solution premise.

The theorem establishes an exact equality. It does not establish a uniform bound for the reader derivative, smallness of the physical residual, a neck-independent constant, a completed operator comparison, or surjectivity. An application away from a zero must retain and estimate the correction term. A later application at a zero can remove it using that actual zero equation.

## Source and API checks

A mechanical comparison of the complete theorem header with the production theorem succeeds after exactly the intended changes: the new theorem name, removal of `hzero`, and addition of the reader-derivative residual summand. No other hypothesis, quantifier, argument order, or main residual-derivative term changes.

The complete proof body is byte-identical to the original after reversing only two intended edits: restore the three zero-specific simplification entries, and remove one added `congr 1`. Thus the chart chain rule, Hamiltonian chain rule, mixed-derivative proof, and actual residual derivative construction are unchanged.

The pinned `HasFDerivAt.clm_apply` theorem returns the derivative `(c x).comp u' + c'.flip (u x)`. Applying it to `H` and the actual residual therefore yields exactly the two outer summands retained here. Its public availability is established by the chain through `SpatialChartHamiltonianDifferential`, `SpatialChartCRDifferential`, `SpatialChartMixedDifferential`, and `Mathlib.Analysis.Calculus.ContDiff.Comp`, which publicly imports `FDeriv.CompCLM`. The source also directly uses `import all SpatialChartMixedDifferential`, providing the two private helper theorems that it references.

After the existing simplification and mixed-derivative rewrites, the extra outer `congr 1` removes the shared residual-correction summand from the equality; the original inner congruence step reduces equality under `H(z,x)` to the additive rearrangement. The existing `abel` then has precisely that commutative additive goal. This source-level goal analysis identifies no concrete new elaboration blocker, but does not substitute for running the pinned compiler.

## Assessment

This is the correct unrestricted product rule underlying the production theorem at a zero. It keeps the nonzero-residual term that a central-preglue comparison must account for. No mathematical mismatch was found within this bounded statement, and no change to the paper is justified by this review alone. Any subsequent uniform residual-reader estimate must be reviewed against its own actual geometry and constants.

No proof file, controller, manifest, cache, or producer evidence was modified. The theorem remains an uncompiled research candidate outside accepted production contributions.

