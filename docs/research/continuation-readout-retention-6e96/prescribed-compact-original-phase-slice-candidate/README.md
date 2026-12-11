# Original prescribed endpoint phase-slice inverse

This is an uncompiled, research-only source checkpoint. It extends the exact retained endpoint tuple from `6e588df9716ace2f71652f6b91b8f3d168749efa` with the inverse of its completed derivative on the kernel of the **fixed original paper phase**.

## Result

For each signed selected compact endpoint, the same target operator D, original phase covector σ, and physical translation v already satisfy Fredholmness, surjectivity, index one, Dv = 0, and σ(v) = 1. The production theorem `stripIndexRealization_of_normalized_kernel` gives an onto Fredholm restriction of index zero. The pinned TauCeti/Mathlib APIs therefore supply a continuous linear equivalence
`I : sigma.ker ≃L[ℝ] StripLp 4`
whose forward map is literally D restricted to that kernel.

The returned `R = sigma.ker.subtypeL.comp I.symm.toContinuousLinearMap` satisfies:

- `D.comp R = id`;
- `R.range = sigma.ker`;
- injectivity of D on that same kernel;
- R(Dz) = z − σ(z)v, using the same retained physical translation;
- ‖Ry‖ ≤ ‖I⁻¹‖ ‖y‖.

The full original tuple and the already proved derivative of the original nonlinear phase along physical translation are retained. The two public input telescopes are byte-identical to the preceding original-phase theorems after the disclosed theorem/result-name substitutions. No normalization, index, inverse, or replacement-phase premise is added.

## Scope

This supplies an actual bounded **endpoint** slice inverse. Its covector is the unshifted endpoint functional with the original signed reference-neck data and correction still inside the original phase. A current-neck cut/patched column and its directional/smooth weight densities are later objects; no exact-one claim is made for them. The bound uses the norm of this actual inverse and is not a uniform finite-family estimate.

The inspected production splice theorem accepts linear local right inverses, so this endpoint result does not require a new full Fréchet-derivative theorem for the nonlinear original phase. A later nonlinear slice identification or the complete preglued one-phase inverse retains its separate derivative, cut/patch and density obligations.

## Review and validation

The complete source, primary API pins, exact public-input/predicate erasures and source census are in `PROVENANCE.json`. The earlier original-phase root review is independently pinned there. Latest same-P zero recovery remains `38be4c82f3c3302fccf0ffcb21d5db4b297901c6`.

There are two public theorems, one public predicate definition, one private proof helper, one private named Fact theorem and three private named NormedSpace definitions. Actual generated declarations must be inventoried by the later fresh audit. Native execution is unavailable; this checkpoint claims no compilation or acceptance. No production owner, controller, workflow or cache is changed.
