# Uniform analytic correction for the original relative continuation families

## Scope and integration boundary

This work addresses exactly
`cylindrical-continuation-energy--analytic-correction-bound`.
It supplies estimates for the actual compact and prescribed moving relative
families constructed in PR #67, at the same originally supplied selected
members. It does not construct replacement endpoint data or select a new
regular member downstream.

The family sources are pinned to
`32eb0c811b2ddaf3abd924318d4231ed5cc285e0`. They are consumed unchanged.
That predecessor PR is a separate claimed lane and remains subject to its
own acceptance. Strict checking of this estimate is not acceptance of the
entire parameter-data action. The main blueprint action remains **Open**.
Source integration and exact-constructor theorem acceptance alone do not
close the original action: the unchanged predecessor contract still
mentions additional finite selected `K` faces, while the constructed
inverse families have the finite identity face and original selected
broken faces. The same-family identification under that broader original
contract must be resolved before promotion. No statement is silently
narrowed here. No geometric area, cap,
class, index, regularity,
compactification, gluing or count-identity action is promoted here.

Mathematical and executable reviews of the exact-constructor estimates
are complete for proof source
`54ce3384e31724ea978b53ad27bb91598b5cc5a6`, strict run `47806765541`,
artifact `16052889251`. All six implementation modules and their exhaustive
audit passed with warnings treated as errors. Independent review checked
the seven exact source hashes, strict receipts and all 42 output parts;
the actual-origin audit contains 79 declarations, including 41 private
declarations and all 33 expected public heads, with only `propext`,
`Classical.choice` and `Quot.sound` permitted recursively.

An independent strict consumer also passed: it derives a single bound for
arbitrary nonnegative neck sequences without bounding the sequence,
bounded relative parameter sequences, varying full endpoint paths and
the actual compact strips. Its complete moving signatures and three
final-head axiom readbacks were checked, together with all 54 recorded
input hashes and six output parts. This accepts the concrete theorem
sources for additive integration. The separate original-action and
same-family qualification above remains in force.

The durable evidence folder contains the
[verification decision](native-relative-continuation-curvature/verification.json),
[independent mathematical and executable review](native-relative-continuation-curvature/referee-review.md),
[reviewed source manifest](native-relative-continuation-curvature/reviewed-sources.json),
raw strict receipts, the full declaration audit, and the independent
consumer source and output. The
[successful workflow](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47806765541)
is pinned to the proof source above. Later evidence-only commits do not
change these reviewed Lean sources. See the
[evidence index](native-relative-continuation-curvature/README.md) for the
compact bundle and the explicitly recorded inherited foundation.

## Original action

> For the same required full-product continuation family, the ordered
> Hamiltonian end-integral difference minus the integrated curvature is
> bounded above by one constant for every required neck length.

The original witness requirements are retained: the fixed graph, the
original ordered endpoints and full chord paths, boundary labels or moving
tracks, one admissible family and its originally selected members. The
analytic statements use no coefficient field or character and impose no
new condition on them; those separate choices are untouched. The constants
may depend on these fixed data
and on a prescribed radius for the relative parameter. They are chosen
before the neck, the relative parameter inside that ball, and the strip.
In particular, no compactness of an infinite-dimensional parameter ball is
used, and the set of neck lengths is not replaced by a compact interval.
The neck quantifier covers every nonnegative finite real length, including
arbitrary unbounded sequences approaching the broken limit. Infinity is
not introduced as a new `ContinuationStrip` datum; compactification and
the analysis of the broken limit remain separate obligations.

## Mathematical argument

Write `openStrip` for the original source `ℝ × (0,1)` and use the native
curvature, the longitudinal derivative of the actual Hamiltonian. For any
fixed translation `r`, translation invariance of the strip measure gives

\[
\int_{\mathrm{openStrip}}
 |\kappa_D(z+(r,0),v(z))|\,dz
 =
\int_{\mathrm{openStrip}}
 |\kappa_D(z,v(z-(r,0)))|\,dz.
\]

The shifted map remains in the same compact target window. This identity
applies to arbitrary continuous confined maps; it does not assume the
uniform energy conclusion that the larger argument is trying to prove.

The original single-family allowance is the existing
`AdmissibleContinuationFamily.curvature_bound`. Its construction in
`JainFirst/Unconditional/ContinuationData/PerturbationCore.lean` proves that field
from bounds for `scalarHilbertMap`, its first derivative and the fixed
cutoffs. The compact and cylindrical family constructors already supply
it. The new argument derives the bound for the assembled neck-dependent
relative datum; no uniform estimate for that datum is an input hypothesis.

### Prescribed moving family

The datum is the literal `translatedData` from the predecessor. At fixed
selected parameters `bfirst`, `bsecond`, its two parameters are shifted by
`relativeScale T • c.1` and `relativeScale T • c.2`. The Hamiltonian has the
original autonomous endpoint Hamiltonian and the two translated selected
auxiliary profiles, multiplied by `gate T`. Both scalar multipliers lie
between zero and one for every nonnegative `T`.

Differentiation is with respect to the source coordinate, with `T` fixed.
Thus derivatives of either neck multiplier do not occur. The exact
curvature formula, the triangle inequality, translation invariance and the
existing admissible-family estimates imply

\[
\int |\kappa_{T,c}(z,v(z))|\,dz
 \le B_0+B_1\lVert c\rVert
\quad(T\ge0).
\]

If the two original estimates have constants `Aplus,Cplus` and
`Aminus,Cminus`, admissible choices are

\[
\begin{aligned}
B_0&=A_+ + C_+\lVert b_{\mathrm{first}}\rVert
       +A_- + C_-\lVert b_{\mathrm{second}}\rVert,\\
B_1&=C_++C_-.
\end{aligned}
\]

The estimate includes neck zero and overlapping transition supports. No
separation assumption is made. On a closed ball of radius `r`, the bound
is `B0+B1*r`, independent of the neck and of the map.

The native attachment derives confinement directly from
`native_continuation_mem_window` for the actual strip in the buffered
window, with the original lower track, upper brane and full endpoint
chords. The two private attachment lemmas derive the required boundary
bounds from the original profile estimates and horizontal tails. They
retain the original almost-complex structure and use its splitting only
outside the tight rectangle. The Hamiltonian vector field vanishes outside
the larger confinement window by the original perturbation support and
the retained zero Hamiltonian.
The final statement does not assume confinement as a new hypothesis, and
the argument requires no free-region visit or compactification. The same
retained endpoint Hamiltonian is proved to be zero, so both ordered
endpoint integrals are zero. The bound for `- integral curvature` follows
from the absolute-integral bound. Both starting directions are retained.

### Compact fixed-boundary family

The base `compactRoundTrip` passes through the same two supplied members.
For `0 <= T <= 1` it is a compact smooth family stationary outside one
common longitudinal interval, so the existing compact-family curvature
theorem gives a uniform bound.

For `T >= 1`, every source point has a neighborhood on which the actual
Hamiltonian equals one of the translated original Hamiltonians. The two
local descriptions cover the seams because both selected members agree
with the same middle strip datum. Equality of derivatives and the
translation identity bound the total curvature by the sum of the two
original allowances. This controls the complete nonnegative neck range.

The additional relative Hamiltonian is treated separately from this base
round trip. The native `perturbHamiltonian` convention subtracts that
Hamiltonian, and its coefficient is between zero and one. The pure
perturbation curvature is the difference of the original family curvatures
at parameter zero and at `c`, so the original affine estimate bounds it.
This proves an affine bound for the actual
`selectedCompactRelativeData Qf Qr bf br T c` without changing `bf` or `br`.

The fixed endpoint Hamiltonian is continuous on the compact time interval
times the sphere product. Its time integral is uniformly bounded for
every full continuous endpoint path. Combining the ordered difference
with the absolute curvature integral yields one constant `C` such that

\[
\mathcal H_A(\mathrm{input})-
\mathcal H_A(\mathrm{output})-
\int\kappa_{T,c}(z,u(z))\,dz\le C
\]

for every nonnegative neck, every relative parameter in the prescribed
ball, and every native strip at those exact data. Lower and upper boundary
conditions and both full endpoint paths remain explicit in the theorem.

## Source map

All six implementation files lie in `JainFirst/Pairwise/`.

| File | Public theorems | Purpose |
| --- | ---: | --- |
| `NativeRelativeContinuationCurvatureTools.lean` | 11 | Source derivatives, integrability, translation identity and the pure relative perturbation allowance. |
| `NativeRelativeContinuationEndIntegralBound.lean` | 3 | Compact-target integral bound for all full paths and their ordered difference. |
| `NativeRelativeContinuationCompactCurvature.lean` | 4 | Local translated derivative identity and all-neck base compact curvature bound. |
| `NativeRelativeContinuationCompactCorrectionBound.lean` | 3 | Affine curvature and ordered correction of the exact selected compact relative family. |
| `NativeRelativeContinuationMovingCurvature.lean` | 8 | Exact moving curvature, all-neck translation estimate and parameter-ball bound. |
| `NativeRelativeContinuationMovingCorrectionBound.lean` | 4 | Original native confinement and endpoint readback, both-direction relative correction and one-way selected-family correction. |

`NativeRelativeContinuationCurvatureAudit.lean` directly imports all six
origins publicly and with `import all`. It checks all 33 expected public
heads for exported theorem kind and exact origin, then enumerates every
actual originating declaration, including private and generated ones. It
recursively permits only `propext`, `Classical.choice` and `Quot.sound`.
Missing roots, missing heads, wrong origins, hidden heads and additional
axioms are errors.

## Manuscript correspondence

The new paragraph “Uniform curvature along the relative homotopies” in
§3.1 makes the all-neck argument explicit. It records the decaying relative
parameter, the fixed selected members, the source derivative, the
translation estimate and the additional compact relative perturbation.
It includes overlapping supports and the zero neck, then adds the analytic
allowance to the separately supplied geometric area bound.

The native correction is `Hplus(input) - Hminus(output) - integral kappa`.
The manuscript uses the opposite Hamiltonian sign convention, so its
curvature enters the energy identity with a plus sign. The estimates are
for absolute curvature and therefore agree under that convention change.
The manuscript's earlier continuation-energy sentence is reserved to the
predecessor PR; this change preserves that edit when stacked on its branch.

This fills an omitted analytic argument in the paper. It does not certify
the other geometric or analytic obligations mentioned in the surrounding
discussion, and it does not assert an unconditional proof of Jain's
conjecture.
