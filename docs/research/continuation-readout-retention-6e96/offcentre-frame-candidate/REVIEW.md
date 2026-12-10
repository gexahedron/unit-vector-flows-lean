# Actual off-centre ordinary/pre-glue frame changes

**Status: UNCOMPILED; independent source/API review pending.**

This bounded source package advances action
`continuation-maps--breaking-sliced-inverse` (#213). It contains two
modules, five public theorem candidates and two concrete definitions.
It changes no production source, controller, workflow, contribution
manifest, paper text or earlier frozen candidate.

## Result on the actual splice

For the same original ordinary `CompletedPhysicalSection C` and the
literal negative or positive breaking family `T`, the package derives
one recovery function `Q`, one positive rate greater than the original
weight `δ`, and one positive bound `B`, before every sufficiently large
neck `R` and every original proof `hR : T.start ≤ R`.

Let `W = T.frames R hR`. Let `ξ_R` be the same actual recovered
coordinate from the frozen original-radius recovery theorem. Its
ordinary source point is `q = z + (R,0)` for the negative splice and
`q = z - (R,0)` for the positive splice.

The two concrete finite fields are

```text
M_R(z) = preglue centre Gram reader
           composed with original ordinary vertical derivative at (q, ξ_R(z));

N_R(z) = original ordinary Gram reader at (q, ξ_R(z))
           composed with preglue centre vertical derivative.
```

The final theorems prove that these are the opposite literal frame
compositions:

```text
M_R(z) = W.tube.frame 0 z ∘ (C.tube.tube_frame q (ξ_R z))⁻¹,
N_R(z) = C.tube.tube_frame q (ξ_R z) ∘ (W.tube.frame 0 z)⁻¹.
```

The ordinary frame in this formula is genuinely off-centre. It is not
silently replaced by `C.tube.frame 0 q`.

Consequently, both inverse identities hold on the actual splice.
Both fields are locally smooth, and their values and full source
derivatives obey

```text
‖M_R(z)‖ + ‖D M_R(z)‖ ≤ B,
‖N_R(z)‖ + ‖D N_R(z)‖ ≤ B.
```

The package also derives exponentially small full first-jet differences
from the earlier centre Gram expressions `M₀` and `N₀`:

```text
‖M_R(z)-M₀(z)‖ + ‖D M_R(z)-D M₀(z)‖
  ≤ B * exp (-(rate * (R / 2))),
‖N_R(z)-N₀(z)‖ + ‖D N_R(z)-D N₀(z)‖
  ≤ B * exp (-(rate * (R / 2))).
```

The centre expressions are used only as bounded analytic comparison
fields on this window. No inverse identity or physical equality is
asserted for those centre expressions on the splice.

## Every original recovery certificate is retained

The final existence theorem retains, at the same `Q`, all the
certificates from the preceding recovery theorem:

- `ξ_R(z)` lies in the ball of the whole original `C.tube.radius`;
- the original geometric coefficient-domain membership holds;
- `C.tube.tube(q, ξ_R(z))` equals the literal `W.tube.map 0` centre;
- this physical equality holds as a full source germ near `z`;
- `ξ_R` is locally smooth;
- its value and full derivative have the same exponential rate.

The final bound is enlarged to include the original recovered-state
constant as well as the new frame constants. Thus later proofs may use
all those facts about this exact witness, without selecting another
recovery function or combining unrelated existential choices.

The domain remains the literal width-two splice window inside
`openStrip`, including its horizontal endpoints. The original tube
radius, weight, stage, end chords, family, component map, transport
frame, ordinary operator, translation kernel and phase data remain
unchanged.

## How the source bounds are derived

The fixed preglue coefficient data give the compact feature set
`A.featureSet`, centre readout injectivity, globally smooth readout,
and the original feature-jet bound `A.jetBound`.

The original ordinary chart gives the compact feature range of its
actual transport and the derivative estimate
`2 * ‖C.background‖`, from the actual retained background identity.

Production
`exists_mixedStageCompatibleCoreSpatialCoefficientDomain` gives an
open neighbourhood of that same compact ordinary feature range and
one positive radius `ρ` on which the original ordinary reader is
smooth. This is an auxiliary finite-domain witness for the same
canonical formula and transport. It is not a new chart, selected
regularity witness, or replacement radius of `C.tube`.

The two finite formulae are written as

```text
Φ₀((preglueFeature, ordinaryFeature), x),
Φ₁((preglueFeature, ordinaryFeature), x).
```

Their smoothness follows from the smooth Gram left inverse on
injective maps and the smooth original ordinary reader on its
production coefficient domain.

The frozen regional finite-difference estimate is applied on the
compact product of the two feature carriers. Its parameter derivative
bound is derived as
`max A.jetBound (2 * ‖C.background‖)`, using the actual source
translation derivative. It gives, for each formula, the bound

```text
‖Φ(a(z), ξ(z)) - Φ(a(z), 0)‖
  + ‖D[Φ(a,ξ)-Φ(a,0)](z)‖
  ≤ B_difference * (‖ξ(z)‖ + ‖Dξ(z)‖).
```

Only local smoothness and smallness at the evaluated point are needed.
No global smallness of `ξ` outside the application region is assumed.

The earlier centre-field estimate bounds the zero-displacement fields
uniformly before every preglue member and every source shift.
The ordinary derivative subtraction rule and the triangle inequality
give the absolute bounds at the off-centre state.

Finally, the actual original-weight recovery theorem derives
`‖ξ_R‖ + ‖Dξ_R‖ ≤ B_state * exp(-rate*R/2)`. Increasing only the
eventual neck threshold makes this quantity less than both the
auxiliary finite-domain radius and one. Substitution gives the
uniform frame bounds and the exponentially small first-jet changes.
No comparison-map bound is added as a premise.

## Why the two finite fields are true inverses here

At an arbitrary point of the original radius ball, production
`mixedStageCompatibleCoreSpatialVertical_eq_tube` identifies the
ordinary vertical derivative with the ambient inclusion differential
composed with the inverse of the actual `C.tube.tube_frame`.

Production `mixedStageCompatibleCoreSpatialRead_eq_tube` identifies
the original ordinary Gram reader with that same actual frame on
physical tangent vectors. Its coefficient-domain premise is derived
by `mem_coefficientDomain_of_tube` from the original radius-ball
membership and `C.compactTube_eq`.

On the preglue side, production `readout_vertical_centre_frame` and
the actual fixed centre injectivity identify its vertical derivative
and Gram reader with the literal `W.tube.frame 0`.

The recovered physical equality places both calculations at the same
point of the target manifold. Each reader is evaluated on that common
physical tangent image. The resulting opposite frame compositions
prove both inverse identities. The proof does not infer inverse
relations merely from injectivity or from equality of ambient values.

## Premises and scope boundary

The final adapters explicitly work with finite-dimensional feature
space `F` and chord-coordinate space `X`, as in the frozen recovery
package. They use only the original `T`, original `C`, original
endpoint-rate supplier at the same `δ`, and original exact collar.
The analytic helper allows arbitrary local displacement fields; the
final actual-splice theorem derives every smallness and norm bound
from the original matched end jets.

No Hamiltonian equality `hH` is needed for this frame statement.
When identifying the ordinary finite coefficients with the literal
geometric pair coefficients in a subsequent covariance argument, that
identity must still come from the original ordinary datum. It is not
inferred merely from the weak type of `C`.

This checkpoint does **not** prove residual-aware coefficient
covariance. The nonzero physical residual on the splice still creates
the reader correction, and no zero-residual intertwining theorem is
applied here. It also does not construct a global completed coordinate
state, assert strip-boundary trace preservation, use a weighted source
translation isometry, or assemble the cut/patch inverse.

## Dependencies and validation

The accepted analytic dependency is `RegionalReadoutJets` at source
commit `823065e09d10b0251c770b0f399ce9424fd15f50`, owner SHA256
`a4fd6db12a10b2cd9125d5e6358b0078d744aeb0d4f04d0a0aac51637e6c266d`.
Its successful hosted gate does not constitute validation of these new
modules or their other research dependencies.

The frozen centre bound is from `43724351`; the frozen regional
first-jet and actual recovery inputs are from `d19f9d00`.
Their independent source reviews remain distinct from compiler
acceptance. The provenance lists the exact direct research sources,
key production sources and private declaration imports.

No Lean executable, Lake command, compiler, audit, workflow or cache
operation was run for this checkpoint. Proof elaboration, implicit
arguments, rewriting and instance synthesis remain future compiler
gates. Source inspection and exact hashes are not kernel acceptance.

Publication used retained in-memory source after a local write failed
because the shared workspace capacity was exhausted. The certificate
retention edits are included in the final source text. Immutable
public readback is checked against that exact retained text. No
unrelated file or cache was removed to make room.
