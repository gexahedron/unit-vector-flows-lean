# Actual finite-reader residual term: identity, uniform bound, and decay

**UNCOMPILED source candidate. Independent source/API review and compiler acceptance
are pending.** This is a source-only continuation of action #213. Production,
contribution manifests, workflows, accepted evidence, and previous frozen candidates
are unchanged.

## Concrete result

The candidate derives a bound for the fibre derivative of the actual preglue's
finite output reader, places the resulting residual term in the derivative of the
literal zeroth coefficient, and proves exponential decay of that term for the original
negative and positive breaking families.

No derivative bound, physical residual estimate, decay exponent, pointwise component
equality, or zero preglue equation is supplied as a new hypothesis.

## The exact term

Let `A = T.coefficients` be the original data fixed before the neck, and let
`W = T.frames R hR` be the actual retained section. At a fixed source point `z`, put

\[
\begin{aligned}
  f &= \operatorname{stripMap}(W.\mathrm{features})(z),\\
  V(v) &= D_v A.\mathrm{readout}(f,v),\\
  \rho(v) &= \operatorname{GramLeftInverse}(V(v)),\\
  F_z(v) &= A.\mathrm{zeroth}(W.\mathrm{background}(z),v).
\end{aligned}
\]

The concrete definition `preglueOutputReader` is exactly this Gram reader, with
feature and fibre coordinates still variable. The definition
`preglueReaderResidualCoefficient A W z` is the endomorphism

\[
 E_W(z)e =
     \bigl(D_v\rho(0)[e]\bigr)
     \left(d\iota_{u_W(z)}\mathcal R_K(u_W)(z)\right),
\]

where `u_W` is the original centre map and `K` is the original continuation datum.

It is not defined as the desired whole splice defect. Its identity as a term in the
actual coefficient derivative is proved separately.

## Six proved source statements

| Theorem | Result |
|---|---|
| `exists_uniform_preglueOutputReader_fibre_deriv_bound` | One nonnegative bound for the fibre derivative of the literal reader at coordinate zero, for every original retained feature. |
| `preglue_zeroth_vertical_eq_ambientResidual` | `V(0) F_z(0)` is the actual ambient continuation residual of the retained centre. |
| `preglue_zeroth_fderiv_eq_reader_plus_residual` | The exact zeroth-coefficient derivative splits into the reader applied to the derivative of `V F_z`, plus `E_W(z)`. |
| `exists_uniform_preglueReaderResidualCoefficient_bound` | One constant before every centre and admissible frame, bounding `‖E_W(z)‖` by that constant times the actual ambient residual norm. |
| `negative_preglueReaderResidualCoefficient_exp_of_original_weight` | Exponential decay of `E_W` for the original negative breaking, from its original endpoint supplier and exact collar. |
| `positive_preglueReaderResidualCoefficient_exp_of_original_weight` | The corresponding result for the original positive breaking. |

“Proved source statement” describes the supplied proof text. None of these statements
has compiler acceptance in this checkpoint.

## Why the bound follows from the retained data

The set `A.featureSet × {0}` is compact. Every point in it belongs to the open domain
where the vertical derivative of the original readout is injective. The finite Gram
reader is smooth on that open domain. Its derivative is therefore bounded on the
compact set. Restricting that derivative to the fibre inclusion gives a uniform bound
for `D_vρ(0)`.

The constant depends only on `A`. It is obtained before `W`, before its centre, and
therefore before the neck `R` and every proof `hR` that `R` is admissible. The proof
does not use a source derivative bound to stand in for a fibre derivative bound.

This derivative bound is at the actual preglue centre zero. No uniform bound on the
entire open fibre ball is asserted. The original tube radius and original readout are
not changed or replaced.

The operator norm inequality then gives

\[
 \|E_W(z)\| \le B_\rho
  \left\|d\iota_{u_W(z)}\mathcal R_K(u_W)(z)\right\|.
\]

It holds for the actual field at every source point, without a PDE premise.

## Why this is a term in the literal derivative

The production `readout_injective_ball` field holds on the original whole fibre ball.
Consequently the Gram left-inverse identity gives the exact germ

\[
 F_z(v)=\rho(v)\bigl(V(v)F_z(v)\bigr)
\]

at `v=0`. The finite coefficient is smooth on the original coefficient domain.
Differentiating this actual germ yields

\[
 D F_z(0)[e]
   =\rho(0)\bigl(D(VF_z)(0)[e]\bigr)
       +\bigl(D\rho(0)[e]\bigr)V(0)F_z(0).
\]

To identify the last value with the original physical residual, the proof uses
`W.zeroth_native`, the production
`continuationZerothResidualInFrame_eq_framed_origin`, `W.centre_map`, and the existing
`readout_vertical_centre_frame`. Thus the final term is exactly `E_W(z)e`, even when
the preglue residual is nonzero.

The remainder `D(VF_z)(0)` is still displayed as the derivative of the actual finite
ambient expression. The candidate does not identify every comparison with another
component's full first jet or collapse all coefficient differences to `E_W`.

## Decay from the original production suppliers

Each negative/positive theorem takes only the existing breaking family, the original
`EndpointRateSupplier P L₀ L₁ δ`, and the corresponding exact collar. The proof begins
with the same matched-end-jet and coordinate-end-jet blocks used by production
`negative_residual_of_original_weight` and `positive_residual_of_original_weight`.

Those blocks supply a common positive rate `rate > δ` for the same original pieces
and the same retained chord-flow chart. The existing
`exists_negative_ambient_residual_exp` or
`exists_positive_ambient_residual_exp` gives ambient residual decay on the exact
moving splice window. Combining that estimate with the newly derived reader bound
gives

\[
 \exists\,\mathrm{rate}>0,\quad \delta<\mathrm{rate},\quad
 \exists B>0,\quad
 \forall^{\mathrm{eventually}}R,\ \forall h_R,\ \forall z\in\mathrm{openStrip},
 \qquad
 \|E_{T.\mathrm{frames}(R,h_R)}(z)\|
 \le B\,e^{-\mathrm{rate}\,R/2}.
\]

The strict inequality `rate > δ` is retained from the original supplier. The target
here is the unweighted pointwise coefficient norm; it does not replace the original
weighted section estimate or re-centre the weight.

The negative splice window is `|z.1 + R/2| ≤ 1`. The positive splice window is
`|z.1 - R/2| ≤ 1`. Outside the appropriate window the existing `off_splice` theorem
makes the actual residual, and hence this concrete coefficient, zero. This extends
the estimate to the entire open strip. No global zero assumption is made.

The original continuation component remains unshifted. The only translations occur
inside the already established production preglue/tail estimates with their original
signs. No weighted Sobolev translation isometry is used.

## Preserved data and remaining work

The original `T`, `T.coefficients`, `T.frames R hR`, datum `K`, chord-flow coordinates,
full endpoint paths, boundary tracks/branes, radius, original `δ`, and completed
carriers remain unchanged. The supplied ordinary and continuation pieces are the
same objects throughout. There is no new chart, frame family, parameter, or
continuation member selection.

The finite-dimensional hypotheses are those of the retained compact/moving readout
setting. The endpoint decay attachment has the same boundaryless target setting and
finite chord coordinate space used by production residual decay. The frame norm
estimate itself does not require symplectic nondegeneracy or a residual-zero premise.

This does **not** finish the full splice comparison. Remaining work includes the
geometric identification and control of the rest of the first-jet coefficient
difference, the original ordinary endpoint operator/index-one/kernel/phase comparison,
the original weighted cut/patch construction, and the sliced inverse defect estimate.
The ordinary endpoint must still use its existing stage transport and readout APIs.

## Validation and dependencies

Source/API review by the implementation author, exact copy comparison of both
production tail-supplier proof blocks, and local SHA256 checks were performed.
The copied blocks match production exactly after the embedding variable is renamed
from `i` to `incl`. No compiler was run.

The private analytic helper `RegionalReadoutJets.contDiff_readout_fiberDerivative`
is accessed by a direct `import all` of its owning module. Its corrected immutable
dependency is commit `4dd8c3d1a9bb53528d3d1195623e15d55562dca2`, SHA256
`a4fd6db12a10b2cd9125d5e6358b0078d744aeb0d4f04d0a0aac51637e6c266d`.
The source-only checkpoint does not replace the older production file in its base or
grant acceptance to this dependency.

All exact source identities and production proof inputs are in `PROVENANCE.json`.
