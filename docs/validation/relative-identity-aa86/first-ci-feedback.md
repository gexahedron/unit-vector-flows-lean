# First IdentityNative compiler feedback

Status: failed compiler attempt; no acceptance.

- Workflow: https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48446874863
- Job: `148812711076`.
- PR head: `e5d072f1366cbc186c769c36c41118dc574dfb7f`.
- Actual checked merge source: `37c1327a24616df5c39c6ef3bf87a4ae7e9ed2b7`.
- Compiler: pinned Lean 4.36.0, ABI `46bc52e7df9951794fac271d46a5013a`.
- Cached dependencies loaded; the only failed target was `IdentityNative`.
- Saved progress artifact: https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48446874863/artifacts/16356026302
- ZIP SHA256: `34d34b709b67ec9efbc80fc9cba1b0c72be300307438dafd87c67a4f917e553d`.
- Inner checkpoint SHA256: `6f3b2fdf1e58578ce4553ab565dd8473fa4faa14539e65ad3d296262aba9babb`.

## Exact Lean errors

```text
error: JainFirst/Unconditional/RelativeIdentityRegularity/IdentityNative.lean:47:0: Not a definitional equality: the left-hand side
  continuationNativeResidual (ContinuationData.ofStripData A) m z
is not definitionally equal to the right-hand side
  stripResidual A m z

Note: This theorem is exported from the current module. This requires that all definitions that need to be unfolded to prove this theorem must be exposed.
error: JainFirst/Unconditional/RelativeIdentityRegularity/IdentityNative.lean:93:0: Not a definitional equality: the left-hand side
  S.continuationPrincipalInFrame (ContinuationData.ofStripData A) z x
is not definitionally equal to the right-hand side
  S.pairPrincipalInFrame A z x

Note: This theorem is exported from the current module. This requires that all definitions that need to be unfolded to prove this theorem must be exposed.
error: JainFirst/Unconditional/RelativeIdentityRegularity/IdentityNative.lean:101:0: Not a definitional equality: the left-hand side
  S.continuationZerothResidualInFrame (ContinuationData.ofStripData A) z x
is not definitionally equal to the right-hand side
  S.pairZerothResidualInFrame A z x

Note: This theorem is exported from the current module. This requires that all definitions that need to be unfolded to prove this theorem must be exposed.

```

The correction proves the time-pullback tangent-endomorphism formula explicitly, using the existing ContinuationCore proof recipe. The residual and both coefficient equalities then rewrite through that formula. Subsequent compilation and independent review are still required.

