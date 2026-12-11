# Independent mathematical review of the five phase modules

Reviewer: `native_review`, not an author of these five modules.
Date: 10 December 2026.
Verdict: **PASS for the stated mathematical implications and preservation of
supplied data.** This is a fresh source review after the host reset. It is not
a reconstruction of a lost review, a fresh Lean check, an axiom-audit receipt,
or acceptance of the full sliced-inverse action.

## Exact scope and source identities

The review began at restored commit
`a26d2590f8b46f19f71cf651c11869e07f691bd4`. A read-only comparison against
`ba954c9d7dc6e63eec3fb3d8d92eeefb87b80dd9` found no differences in any of the
five implementation files. The review is scoped to the hashes below, not to
unspecified later changes or to every imported Floer theorem.

All five paths are under
`JainFirst/Unconditional/ContinuationBreakingSlicedInverse/`.

| File | Public theorems | Public definitions | SHA-256 |
| --- | ---: | ---: | --- |
| `PhaseBound.lean` | 4 | 0 | `2d49a6bdc93eee533027a382eed2ce6bda0f70a5ba8671fb44bc416ce8511fe3` |
| `PhaseAttachment.lean` | 7 | 0 | `9f8774501c614f5de06d5bd3227fee60927035cc38f75e8acac89f6235a858ac` |
| `PhaseColumn.lean` | 5 | 2 | `7269ffe89e7fffc3a280eae8bbb40425bc391a3979e1377c537ef0e95d5da686` |
| `PhaseColumnResponse.lean` | 9 | 1 | `c828ce48360bc625f44f25662efda7c7da5a27d1bff7e71028fe64df4545bba6` |
| `PhaseFinite.lean` | 1 | 0 | `647bf8b6b076d7a237999c38fc0262bbfa6094bf4207bf02cf99afabaaf09e01` |

This accounts for 29 public heads: 26 theorems and three definitions. The
first module extends the existing
`JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.InteriorPhaseTest`
namespace. The other four are in
`JainFirst.Unconditional.ContinuationBreakingSlicedInverse`.

The proof terms, complete hypotheses, and the three definition bodies were
read. Direct source inspection found no `sorry`, `admit`, new `axiom`,
`unsafe`, or `partial` declaration in these files. This inspection does not
replace the required recursive compiled-environment audit.

## Original source and phase definitions checked

The comparison uses the actual definitions at the same source commit:

- [StripSpaces.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/ba954c9d7dc6e63eec3fb3d8d92eeefb87b80dd9/JainFirst/NativeInterface/V2/StripSpaces.lean):
  `StripW1p δ planes 4` is a closed submodule of the original weighted raw
  three-slot `L⁴` jet space. Its norm is the inherited raw norm. The
  inclusion used below is the literal `subtypeL`.
- [NativeTrinePhysicalPhaseSlicesAmbient.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/ba954c9d7dc6e63eec3fb3d8d92eeefb87b80dd9/JainFirst/Pairwise/NativeTrinePhysicalPhaseSlicesAmbient.lean)
  and [NativeTrinePhysicalPhaseSlicesIndependence.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/ba954c9d7dc6e63eec3fb3d8d92eeefb87b80dd9/JainFirst/Pairwise/NativeTrinePhysicalPhaseSlicesIndependence.lean):
  `InteriorPhaseTest` consists of one smooth compactly supported interior
  cutoff and one fixed continuous linear covector. `sourceFunctional` is
  exactly `ambientFunctional.comp subtypeL`.
- [NativeTrinePhysicalPhaseSlicesPhysical.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/ba954c9d7dc6e63eec3fb3d8d92eeefb87b80dd9/JainFirst/Pairwise/NativeTrinePhysicalPhaseSlicesPhysical.lean):
  `physicalPhase` integrates the inverse-coordinate readout on the same
  compact test support; `shiftedPhysicalMap a m w` is `stripMap m (w-(a,0))`.
  The chart offset and physical map shift are distinct retained arguments.

Writing `β = K.cutoff`, `λ = K.covector`, and `ν = volume.restrict openStrip`,
the functional being estimated is literally

\[
 \Lambda_{\delta,P,a,e}(v)
 =\int \beta(z+(a,0))\,e^{-\delta|z_s|}
    \lambda\bigl(e(v_{\mathrm{raw},0}(z))\bigr)\,d\nu(z).
\]

No module replaces this by a functional on an auxiliary quotient, a
projected trace space, or a differently centred weight.

## PhaseBound: uniformity precedes alignments and trace planes

`exists_uniform_neckScaled_ambient_bound_of_norm_le` fixes `K`, `δ ≥ 0`,
and a common nonnegative operator bound `L`, then chooses one positive
constant before **every** fibre equivalence `e`, shift `a`, and proof
`‖e‖ ≤ L`. This is a genuine strengthening of the older bound whose
constant was chosen after a single fixed equivalence.

The proof uses the original `L^(4/3)`/`L⁴` pairing. A longitudinal support
radius `R` bounds the rescaled test by
`exp(δ*R) * ‖K.cutoff‖_(4/3)`, using
`|a| - |z_s| ≤ |z_s+a|` on the shifted support. The value-slot projection
has norm at most one, and the read map has norm at most `‖K.covector‖*L`.
Only the direct alignment norm is needed; an inverse-alignment norm is not
silently required by this particular bound. Adding one makes the final
constant positive even in degenerate cases.

`exists_uniform_neckScaled_source_bound_of_norm_le` restricts through the
actual submodule inclusion, without a trace projection or a norm change.
The constant is chosen before all plane fields. The isometry theorem takes
`L = 1`; it does not require a continuity or compactness assumption on the
family of isometries. The proof uses `‖e x‖ = ‖x‖`, which also handles a
trivial fibre correctly.

`exists_uniform_source_decay_bound_isometries` cancels the strictly
positive scalar `exp(δ*|a|)` and proves

\[
 \|\Lambda_{\delta,P,a,e}\|\le B e^{-\delta|a|}.
\]

The source norm and weight are unchanged. For `δ = 0` this is a uniform
bound; decay to zero requires `δ > 0`. The statements make this distinction
through their actual formulas and do not assert a zero-weight decay limit.

## PhaseAttachment: equality of the supplied functional

All seven conclusions are valid with the explicit geometric hypotheses.
`continuousLinearMap_eq_of_region` uses equality on an open neighbourhood
of zero and uniqueness of the derivative there to conclude global equality
of continuous linear maps. This requires no finite-dimensional source.

`sourceFunctional_apply_shifted_tube` changes variables by the
measure-preserving longitudinal shift and restricts the integral to the
support where the cutoff may be nonzero. It uses the same tube's actual
unweighted bounded-value reader. The change of variables is `w=z+(a,0)`,
so the reader is evaluated at `w-(a,0)`.

`reference_inverse_readback_of_full_ball` checks chart-source membership
before applying the partial inverse law. Its premise compares every fibre
vector in the **full original** radius ball, at every point of the original
test support. For a state in `T.region`, `T.value_ball` supplies that radius
condition. The support is interior to the open strip, so every longitudinal
translate remains in the closed strip where the tube readback is valid.
The resulting inverse coordinate is exactly `e(T.fullBoundedValue x ...)`.
The reference coordinate is `w-(a₀,0)`, while the moving physical tube is
read at `w-(a,0)`; those offsets are not conflated.

`physicalFunctional_eq_sourceFunctional_of_full_ball` starts with the
**supplied** continuous linear functional `L` and its whole-region scalar
pullback. The verified inverse-coordinate identity proves that its local
values equal the original reader; regional uniqueness then gives
`L = K.sourceFunctional hδ a e` on the completed source. It does not choose
a new phase or a new kernel.

The reference-tube specialization derives the chart-source and chart-graph
premises from the supplied reference tube `S`, its actual partial
Diffeomorphism `C`, the exact radius equality, and the given full-ball
physical tube equality. The isometry preserves the radius ball. Neither
radius equality nor the physical tube comparison is inferred from centre
agreement alone.

The two family theorems apply this equality to the same supplied `L q` for
an arbitrary index type, with varying tubes, plane fields, shifts, and
isometries. The test, reference chart, reference offset, and weight stay
fixed. The bound is independent of the family index. No finite-family or
neck-continuity premise is required for this norm statement.

**Application boundary:** these theorems do not prove that every abstract
retained physical-phase record has the displayed full-ball comparison.
That comparison and the literal whole-region pullback must be instantiated
for the actual selected native continuation family. Equality with a
separately selected convenient phase is not justified here.

## PhaseColumn: actual completed operations and signs

The two definitions have been checked against their imported operations:

1. `physicalDirectionalSource v α hα` applies the existing directional
   multiplier from weight `δ` to weight zero, with `|α| ≤ δ`, retaining
   the source plane field `P`.
2. `physicalPatchedColumn v a α hα b` applies the actual longitudinal
   translation at weight zero, the supplied `StripFibreMap` from
   `shiftedStripPlanes P a` to `Q`, and the actual smooth weight gauge
   from zero back to `δ`.

`shiftedStripPlanes P a side s = P side (s+a)`. The translation reads
`v(z+(a,0))` and is isometric at weight zero. `StripFibreMap` includes both
physical trace-preservation conditions and bounds on the full product-rule
jet; it is not just an arbitrary pointwise matrix. These definitions are
in `StripDirectionalGauge.lean`, `StripSourceTranslation.lean`,
`FibrePartition.lean`, `StripFibreSpliceOperator.lean`, and
`Native/BlockF2WeightGauge.lean`.

The norm theorem is the composition estimate

\[
 \|\operatorname{physicalPatchedColumn}\|
 \le e^{|\delta|}(1+|\delta|)\,
       \|b.\operatorname{sourceMap}(0,4)\|\,(1+|\alpha|)\,\|v\|.
\]

There is no missing exponential translation loss: translation is applied
only after passing to the zero-weight completion. The displayed patch
norm is the norm of the genuine completed source map, including derivative
slots. The theorem does not establish a common bound for arbitrary varying
patches unless their displayed operator norms are controlled separately.

Given the stated almost-everywhere physical **value-slot** identity for
`v`, the directional and patched readbacks preserve exactly that supplied
field `ξ`. The patched raw value is

\[
 e^{\delta(|s|-\sqrt{s^2+1})}\,
 b(z)\bigl(e^{\alpha(s+a)}\xi(z+(a,0))\bigr).
\]

The square-root term is forced by the actual smooth weight gauge and is
retained in the phase formula. The proof transports almost-everywhere
identities only through the measure-preserving strip shift.

On the actual support, the geometric premise `b(z)=e⁻¹` cancels the same
comparison `e` used by the source functional. Thus the exact scaled response
is the compact moment with factor

\[
 \exp\!\left(\delta|a|-\delta\sqrt{(w_s-a)^2+1}+\alpha w_s\right).
\]

This identity allows a general continuous linear equivalence: cancellation
does not require isometry. The crossed-phase theorem assumes that the
**same actual patch** vanishes on the other shifted test support and
correctly concludes an exactly zero response. It does not construct
support separation or a patch family.

**Application boundary:** the value-slot hypothesis is sufficient for a
phase readback. It does not identify `v` with a native autonomous
translation jet, prove its Floer equation, or estimate the equation defect
of the patched column.

## PhaseColumnResponse: normalized signed moment of that same column

`phaseColumnDensity K ξ` is exactly `K.cutoff * (K.covector ∘ ξ)`.
Smoothness of `ξ` on the open strip suffices to make this density continuous
on the whole plane because the cutoff has compact support contained in the
interior. Compact support gives integrability and finite absolute mass.
The normalization hypothesis is the original full-volume integral equal
to one. `integral_phaseColumnDensity` transfers it to `ν` by the cutoff's
vanishing outside the strip.

The density is allowed to change sign. The moment-error theorem integrates
its **absolute** value:

\[
 \left|\int d(w)g(w)\,d\nu-1\right|
 \le \varepsilon\int|d(w)|\,d\nu.
\]

It verifies integrability of both terms and their difference before
subtracting the integrals. There is no hidden positivity assumption on the
covector evaluation or normalized density.

The two quantitative response theorems use the following exact choices:

| Breaking | Shift `a` | Directional exponent `α` | Factor exponent on the fixed support |
| --- | --- | --- | --- |
| Negative | `+ℓ` | `−δ` | `δℓ − δ sqrt((w_s−ℓ)^2+1) − δw_s` |
| Positive | `−ℓ` | `+δ` | `δℓ − δ sqrt((w_s+ℓ)^2+1) + δw_s` |

For `ℓ > 0`, `2R ≤ ℓ`, and `|w_s| ≤ R`, these are the two cases of
`−δ(sqrt(s²+1)−|s|)` at distance at least `ℓ/2` from zero. The imported
`left_diagonal_phase_factor_bound` and `right_diagonal_phase_factor_bound`
were checked against their proofs in
`NativeTrinePhysicalPhaseSliceInverseQuantitativeWindow.lean`: rationalizing
the square-root gap and using `1-exp(-x) ≤ x` gives the claimed `δ/ℓ` bound.
Consequently both actual completed columns satisfy

\[
 \left|e^{\delta\ell}\Lambda(u_\ell)-1\right|
 \le \frac{\delta}{\ell}\int|K.\mathrm{cutoff}\,
                K.\mathrm{covector}(\xi)|\,d\nu.
\]

The finite-neck response is not incorrectly asserted to equal one exactly.
At `δ = 0` the displayed factor is one and the error is zero.

The support-radius theorem chooses one radius from the original compact
support before the neck, alignment, and target plane fields. The two limit
theorems evaluate the actual completed-column expressions along any filter
for which the neck tends to `atTop`. The source state, physical field,
normalized test, and weight are fixed. Alignments and target plane fields
may vary, and only the actual patches' **eventual** plateau identity is
assumed. Eventual positivity and the required support separation follow
from the diverging neck. The explicit upper bound tends to zero and the
squeeze argument yields convergence to one.

This response uniformity needs no uniform alignment norm because of exact
cancellation. It does not by itself give a uniform norm of the columns or
of their patch operators. It also does not allow the normalized test or
physical field to vary arbitrarily along the filter.

## PhaseFinite: the entire supplied finite carrier

`exists_common_physicalPhase_bounds` assumes `[Finite ι]` for the supplied
carrier itself, permits heterogeneous original fibre spaces `E i`, and
fixes one original test `K i` per member and a single common weight `δ`.
It chooses a numerical bound for each member using `PhaseBound`, bounds
the finite range of those numbers, and takes `B = max 1 M`.

The resulting positive `B` precedes **every** carrier member, isometry,
shift, and plane field, and works for both the scaled and unscaled dual
norms. Only numerical constants are selected; no test, weight, phase, or
source space is reselected. An empty carrier is valid: the finite range is
empty and still bounded above, while `max 1 M` remains positive. There is
no hidden `Nonempty ι` or chosen distinguished breaking.

This is a theorem for any supplied finite carrier. It does not prove that
the paper's allowed breaking carrier is finite, nor that a finite list is
exhaustive. To use it for the paper, the actual complete carrier and the
literal retained tests must be supplied. It does not establish uniform
column-response thresholds or finite-family operator inverses by itself.

## Original-action and validation boundary

The modules retain the original reader, weight, trace source, reference
chart where supplied, physical field, and genuine patch map. Constants are
chosen in the advertised order. Both breaking signs agree with the
physical shift convention and the directional-gauge calculation. No
mathematical mismatch was found in these stated implications, and no
manuscript amendment is indicated by this review.

The full action `continuation-maps--breaking-sliced-inverse` remains Open.
The remaining native obligations include attaching the actual selected
physical phase to the full-ball comparison; constructing and identifying
the real component operators in the retained frames; transferring their
regularity and kernel dimensions at the retained weight; constructing the
actual cut/patch maps with both completed partitions and both commutator
estimates; identifying the native translation column and bounding its
actual equation defect; and assembling over the complete allowed finite
carrier. None of those conclusions is inferred from a norm or moment
estimate alone.

No compiler was run and no Lean source was edited during this review.
Fresh owned-root compilation, complete compiled public types and definition
bodies, the recursive actual-origin axiom audit, and evidence acceptance
remain the parent's separate validation tasks.
