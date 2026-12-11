# Homotopy bubble extraction from the existing frozen-family graph

## Proposed deduction and verification boundary

The candidate is the complete original action
`continuation-homotopies--parameter-bubble-extraction`. The mathematical
argument below supplies its varying-family interior and both boundary
cases from existing generic rescaling, area and removal theorems. Independent
mathematical review has passed. This file does not claim that a new homotopy-specific
Lean application has compiled, and does not change the active catalogue.

The complete original node and the exact donor source hashes are retained
in `bubble-extraction-source-bindings.json`. The source baseline for the
homotopy modules is `955a0083379ff33fa7b0405ab27ae731784b13f3`.
The generic bubble modules listed below are also byte-for-byte identical
to the accepted fixed-continuation extraction source
`8ba477c69b4a9a16a9911f3aa651f0b89b4c01d8`, whose acceptance is recorded in
`blueprint/evidence/actual-continuation-bubble-extraction.json` at the
baseline commit. No fixed-datum wrapper is being called with a varying datum.

This deduction proves existence of a nonconstant physical sphere or disc
obtained by actual rescaling at the specified concentration point. It
does not prove a full bubble tree, equality of total native energy,
matching of marks in such a tree, relative-class splitting, index loss,
absence of bubbles, or end-chord completion. Those original obligations
and all original unproved suppliers remain.

## 1. Original objects and the local family

Keep the original graph, incidence enumeration, proper stage (including
the empty stage), retained cylindrical window, height and end-path data,
selected member `A`, both selected comparison members `K1,K2`, complete
end chords, fixed relative parameter `c*`, and fixed Sobolev weight. Start
with the supplied native `H_(tau_n)` solutions, energy bound `B`, shifts
`a_n`, and the point `z0` at which every relative neighbourhood eventually
carries original native energy at least the same positive threshold
`hbar`. There is no shrinking of `hbar` in this extraction argument.

Refine the original sequence by convergence of the necks and the offsets
in the extended real line, exactly as in Sections 3--4 of
`../proof-reduction-3282-equation/equation-passage-review.md`. The local
family readings used here are the same already established algebraic
readings, not a new compactness premise:

| Regime | Smooth family parameter | Source coordinate in that family |
| --- | --- | --- |
| Bounded neck and bounded shift | `p_n=tau_n` | `z+(a_n,0)` |
| Neck tends to infinity, bounded left offset | `p_n=relativeScale(tau_n)` | `z+(a_n+tau_n,0)` |
| Neck tends to infinity, bounded right offset | `p_n=relativeScale(tau_n)` | `z+(a_n-tau_n,0)` |
| Exterior or middle, escaping every transition window | constant autonomous family | `z` |

In each case write the bounded source offset as `b_n`, with limit `b`,
and the bounded parameter as `p_n`, with limit `p`. On one fixed
neighbourhood of `z0`, after discarding a finite prefix, the shifted
original maps `v_n(z)=u_n(z+(a_n,0))` solve the exact smooth-family member
`D_(p_n)` at the source point `z+(b_n,0)` and have its exact actual boundary
tracks. The native density there is exactly the original shifted native
density. This follows from `translatedData_left_affineMember`,
`translatedData_right_affineMember`, `translatedData_exact_tails`,
`translatedData_exact_middle`, and the matching `lowerTrack` identities.
The finite-neck family is `translatedMovingSmoothFamily`; the window
families are `affineSmoothFamily`. The relative perturbation is kept at
its actual value `relativeScale(tau_n) c*` before taking its limit zero.

These are local identities. No translated strip is asserted to be a
global solution of `D_(p_n)`. All raw maps remain the literal smooth
closed-strip maps obtained from the supplied compactified strips.
The limits give exactly the original list `H_T`, `K1`, `K2`, the
intermediate `A` over the other test curve, or exterior `A`, with the
finite source offset retained. In particular no asymptotic chord is
replaced by its value at one boundary.

## 2. One fixed graph problem

Let `G_p=parameterGauge W kappa hkappa p`, with the exact clock appropriate
to the preceding family, tapered to vanish at the upper boundary. Set

```
g_n(z) = G_(p_n)^(-1) (z+(b_n,0), v_n(z)),
w_n(z) = ((p_n,0), g_n(z)).
```

`parameterStraightenedGraph_equation` and
`frozenFamilyLift_holomorphic` make these maps holomorphic on the fixed
local interior for the single structure
`Jhat=frozenFamilyStructure (gaugedGraphFamily ...)`.
The source translation has derivative the identity and the parameter
coordinate has derivative zero. The same identities give smoothness up
to the actual two source edges; they do not require a fixed prelimit
member.

The two graph labels are

```
real parameter axis x source line Im=0 x original outgoing lower support,
real parameter axis x source line Im=1 x original upper support.
```

The auxiliary parameter has imaginary part zero at **both** edges.
Twice applying `graphProductLabel_isLagrangian`, with the actual proper
native embeddings used by `retained_homotopy_small_energy`, gives closed
Lagrangian embeddings of these labels for the product graph form.
`parameterStraightenedGraph_lower`, its upper counterpart and
`planarGaugeMotion_lower_image` give the exact traces.

Choose compact parameter and source sets containing their convergent
sequences and the fixed local source window. Original confinement gives
one compact physical set `K`. `parameterGraphCarrier_isCompact` gives
the compact graph carrier `Khat`. The uniform graph-taming construction
`exists_uniform_graph_taming`, together with
`parameterGaugedStructure_horizontal`,
`parameterGaugedStructure_vertical_tame` and
`frozenFamilyStructure_tame_at`, supplies a product form

```
Omegahat = da wedge db + C ds wedge dt + omega
```

which tames `Jhat` on an open neighbourhood of `Khat`.
The natural product of the original full ambient inclusion with the two
source-plane identities is an isometric smooth immersion, by
`source_graph_embedding_isometry` and
`source_graph_embedding_isImmersion`, applied twice.

These are precisely the target, embedding, tame-open-set and label
hypotheses of the existing generic theorem
`ContinuationBubbles.exists_rescaled_graph_case` in
`RescalingCases.lean`. Its labels are arbitrary; no special wrapper
that gives the upper auxiliary parameter coordinate height one is used.

## 3. Concentration forces an actual graph derivative to blow up

The fixed-datum wrapper `exists_confined_continuation_blowup_centers_of_concentrated_mass`
is not sufficient by itself. Its generic ingredients do suffice.
Apply `exists_abs_eval2_le_ambient_tangent_product_confined` (the source
name uses the subscript character `eval₂`) to the original physical form
and compact physical confinement set. It gives a constant `C0` bounding
the form by the product of embedded tangent norms. Joint smoothness of
the Hamiltonians of `D_p`, the usual smooth Hamiltonian-vector-field
theorem, and compactness of the parameter/source/physical product give
one bound `B0` for the embedded Hamiltonian vector field. This is the
literal argument in `RescalingConcentration.lean`, with the compact
parameter included in the compact base of the same continuous map.

Consequently, on the fixed local window, the exact original density obeys

```
0 <= e_n(z) <= C0 d_n(z) (d_n(z)+B0),
d_n(z) = norm D(iota composed with v_n)(z).
```

The chain rule for the fixed, jointly smooth forward readout

```
P((p,0),g) = (G_p(g)).2
```

and `exists_uniform_embedding_readback_derivative` on the compact graph
carrier bound `d_n` by a constant times the derivative of the embedded
`w_n`. An ambient smooth extension is the existing
`parameterAmbientReadback_smooth`; its `parameterAmbientReadback_recover`
identity supplies the literal embedded physical values. The equivalent
manifold argument uses local immersion retractions, as in the same
generic derivative theorem. There is no inverse-energy readout here.
In fact `exists_uniform_parameter_readback` already packages this exact
bound for arbitrary raw maps and all parameters in a compact set. Apply
it to `y -> v_n(y-(b_n,0))` at `y=z+(b_n,0)` and use the identity derivative
of translation. Adding the constant auxiliary parameter does not change
the embedded graph derivative norm.

Thus a uniform upper bound for the graph derivative on a set gives a
uniform upper bound for `e_n` there. The external generic theorem
`TauCeti.exists_strictMono_tendsto_atTop_of_forall_eventually_le_setIntegral_ball`
applies with the original positive `hbar`, ordinary Lebesgue measure and
the fixed local open window. The two strip edges have two-dimensional
Lebesgue measure zero, so the original mass on each closed-strip
neighbourhood equals its mass after intersecting with the open strip.
This equality applies before the concentration theorem, and again before
the open-window indicator and Fatou steps below; no boundary energy is
discarded. Points are null and small balls have finite
measure. It produces a strict original subsequence and actual source
points tending to `z0` where the graph derivative tends to infinity.
The concentration assumption on all neighbourhoods passes to the local
window by intersecting with a smaller ball. No strict margin above
`hbar`, no lower graph/native energy comparison, and no new concentration
threshold are required.

For source coordinates, either apply this measure theorem first in
`R2` and transport the blow-up sequence with
`Complex.equivRealProdCLM.symm`, or use the corresponding complex
Lebesgue coordinates. Continuous linear coordinate changes preserve
convergence and derivative blow-up; every neighbourhood is allowed in
the concentration hypothesis. No equality of Euclidean and product-norm
balls is assumed. The density integral itself is read by the standard
Lebesgue coordinate equality used in the existing native rescaling
proofs.

The embedded graph derivative is continuous on the closed strip because
the raw maps and gauges are smooth there. Therefore
`StripCompactness.exists_normalized_strip_scales` gives actual Hofer
centres `c_n -> z0`, positive scales `eps_n -> 0`, and radii `R_n -> infinity`
with `eps_n R_n -> 0`, such that

```
eps_n norm D(ihat composed with w_n)(c_n) = 1,
eps_n norm D(ihat composed with w_n)(z) <= 2
   whenever dist(z,c_n) <= eps_n R_n.
```

All refinements are restrictions of the supplied original sequence,
and all centres and scales are retained by the generic output.

## 4. Existing rescaling compactness gives all three limits

Apply `exists_rescaled_graph_case` to the graph problem of Section 2
and the scales of Section 3. Its local regularity/equation/trace premise
is only eventual on `complexStrip intersect ball z0 1`; one may choose
the local window of Section 1 to contain that ball, since each regime
identity holds on every fixed bounded window eventually. This is not
a global fixed-datum hypothesis.

The theorem already proves the trichotomy and all smooth local limits:

* If both rescaled boundary distances tend to infinity, the limit is
  a whole-plane map `Gammahat`, holomorphic for `Jhat`, with embedded
  derivative norm one at the origin.
* If the lower distance has finite limit `b0 >= 0`, the limit is a
  smooth closed upper-half-plane map with boundary on the lower graph
  label and derivative norm one at `b0 i`.
* If the upper distance has finite limit `b0 >= 0`, the same conclusion
  holds with the upper graph label. The source affine map has scale
  `-eps_n`; it is a holomorphic rotation and dilation, not complex
  conjugation.

The output includes actual local uniform convergence and all chart
jets of the literal rescaled maps. It confines the limit to `Khat`.
Its implementation is already split into
`exists_smooth_plane_graph_limit_of_normalized` and
`exists_open_tame_halfPlane_graph_limit_of_normalized`; the latter
constructs the open target, its closed restricted Lagrangian label and
the closed-edge convergence. Nothing new about elliptic boundary
regularity is being assumed here.

The two auxiliary projections of the rescaled maps converge explicitly:
their parameter coordinate is `(p_n,0)`, and their graph source coordinate
is the affine source point plus `(b_n,0)`. Since the affine centres tend
to `z0` and `eps_n -> 0`, the limit satisfies

```
Gammahat(z) = ((p,0), Gamma(z)),
(G_p(Gamma(z))).1 = q0 := z0+(b,0).
```

Both projections are constant on the plane or closed half-plane; their
within-source derivatives vanish. Projecting the exact formula
`frozenFamilyStructure_apply` therefore makes `Gamma` holomorphic for
`parameterGaugedStructure ... p`. It is not necessary to take a limit
of a separately normalized varying almost complex structure.

The derivative normalization proves nonconstancy. For the half-plane use
`nonconstant_halfPlane_of_normalized_embedded_derivative`; the plane
case is the same constant-function derivative contradiction. With both
auxiliary projections constant, a constant physical map would make
`Gammahat` constant, because `G_p` is a diffeomorphism. The extracted
physical map is therefore nonconstant, not merely its source graph.

## 5. Finite graph area and finite physical area

It is sufficient here to prove finite area. The extraction-only contract
does not ask for a sharp native energy bound for the bubble. This avoids
repeating the separate exact native-density readback calculation in
the fixed-datum `native_boundary_local_graph_readout` wrapper.

On one fixed bounded neighbourhood `U0` of `z0` in the open strip,
`exists_uniform_family_graph_density_le` gives one constant `CE` with

```
0 <= graphDensity_n(z) <= CE (1 + e_n(z)).
```

Use the graph form `Omega=C ds wedge dt+omega` chosen in Section 2.
`frozenFamilyLift_density` says that adding the constant auxiliary
parameter contributes exactly zero area, so this is also the
`Omegahat` area density of `w_n`. The source translation again has
derivative the identity. Both family identities and the estimate are
used only on `U0` where they hold literally.

The original density is nonnegative and integrable; translation preserves
its measure and its total integral, so its integral on `U0` is at most
the original bound `B`. The graph density is continuous on the local
interior and therefore measurable. The existing external
`TauCeti.integrableOn_of_le_mul_add` supplies its integrability on `U0`;
its integral is bounded by the finite constant `CE(area(U0)+B)`.
Equivalently the slightly larger bound returned by
`setIntegral_le_mul_measureReal_add_setIntegral_of_le` suffices.

Extend this density by zero outside `U0`, producing nonnegative
integrable functions on the whole complex plane. The boundary has
measure zero, so no assertion about the prelimit density on a diameter
is needed. The affine rescalings eventually lie in `U0` at every plane
point, and at almost every half-plane point in the boundary branches.
This is given by `planeAffine_hofer_windows`,
`boundaryAffine_eventually_interior`, and
`boundaryAffine_original_attaching_point`.

The actual first-jet convergence from Section 4, smoothness of the fixed
form `Omegahat`, and the ordinary chain rule for a complex affine map
give pointwise (or almost-everywhere) convergence

```
eps_n^2 graphDensity_n(affine_n(z))
   -> boundaryAreaDensity(Omegahat,Gammahat)(z).
```

For the upper boundary the affine scale is `-eps_n`; its squared
Jacobian is still `eps_n^2`. Apply the already generic
`rescaled_interior_mass_le` for the whole plane, or
`rescaled_signed_window_mass_le` on the closed half-plane. These
theorems accept arbitrary nonnegative integrable densities and their
actual limits. They provide integrability and a finite bound for the
limit graph area directly; they impose no fixed native continuation
datum.

Now the parameter and source projections of `Gammahat` are constant.
The auxiliary and source-plane two-forms therefore vanish on its
derivatives. Write `Gamma(z)=(q0,x(z))` and

```
v(z) = (G_p(Gamma(z))).2
     = planarGaugeMotion W (kappa(p,q0)) x(z).
```

`parameterGauge_mfderiv_vertical` identifies its physical derivative
with the vertical fibre derivative. The already accepted exact theorem
`planarGaugeMotion_preserves_native_form` gives

```
boundaryAreaDensity(omega,v)
    = boundaryAreaDensity(Omegahat,Gammahat)
```

on the plane or closed half-plane, with within-source derivatives in
the latter case. Thus the original physical map has finite area, with
no parameter-derivative error and no non-symplectic projection error.
This is an equality only for the vertical limit; it does not assert
equality of prelimit graph area and original native energy.

## 6. The original frozen equation, boundary and compactification

The projected graph equation from Section 4 has exactly the form needed
by `frozen_physical_equation_of_graph`, with
`G=parameterGauge ... p`, `D=D_p`, and constant original source `q0`.
It yields smoothness and holomorphicity of `v` for
`D_p.complexStructure.freezeSmooth q0`. The Hamiltonian horizontal
terms disappear because the source derivative is zero; the original
Hamiltonian and almost complex structure were retained before this
step. `continuation_frozen_tame` proves tameness of this precise frozen
structure.

The physical map is confined to the same original compact `K`:
compose graph-value convergence with the jointly smooth forward gauge,
use its exact recovery identity, and use that `K` is closed. This
argument uses the same rescalings and subsequence throughout.

In either boundary branch, the fixed graph label and the forward gauge
give the actual physical frozen label at `q0`. For the lower branch it
is the full original lower support for the smooth profile
`PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile
  (kappa(p,q0))`. The equality is
`planarGaugeMotion_lower_image`, combined with the exact clock identity
in the relevant regime. That support has the required actual closed
Lagrangian embedding: use `lowerBrane` with this literal smooth profile,
then `lowerBrane_support`, `lowerBrane_isLagrangian` and
`lowerBrane_isProperMap`. All retain the same original compact brane
factor, as in `SelectedGradient.lean`; no model Lagrangian is substituted.
For the upper branch the clock vanishes and the same original
`upperBrane` and its proper Lagrangian embedding apply.

Apply the generic confined removal/compactification theorems

* `CrossBlock.Confined.exists_holomorphicSphere_of_finite_area_plane_confined`,
* `CrossBlock.Confined.exists_holomorphicDisc_of_finite_area_halfPlane_confined`.

Their inputs are now all supplied: the original symplectic ambient,
the actual frozen tame structure, smooth holomorphicity, finite physical
area, compact physical confinement, and, for the disc, the actual
proper Lagrangian boundary. They retain the same affine physical map,
so the nonconstancy proved in Section 4 remains. The disc map uses the
usual Cayley transform, including the point at infinity on its actual
boundary; there is no replacement of the physical bubble by a chart map.
The existing `finite_area_boundary_bubble_of_frozen_graph` is also
directly applicable after dropping the constant auxiliary parameter.

This proves the full requested extraction at an interior or boundary
concentration point, in every original parameter regime and for both
Boolean directions. It needs no bubble-free assumption, no already
completed compactification of the homotopy moduli space, and no energy
or relative-index comparison beyond the explicitly supplied energy bound.

## 7. Exact external reuse and remaining adapter cost

The external measure-theoretic supplier was read at the dependency
revision already pinned by the project:

<https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/MeasureTheory/Integral/EnergyConcentration.lean>

Its concentration-to-blow-up theorem quantifies over arbitrary densities
and arbitrary control functions; it has no fixed-datum, manifold or
almost complex hypothesis. Its `integrableOn_of_le_mul_add` is likewise
generic. No dependency upgrade is needed. The substantial elliptic
rescaling and removal work is already in the project's accepted
continuation extraction and confined compactness modules.

The family-specific remaining assembly is explicitly accounted for
above: the already reviewed local regime identities, constant-parameter
graph lift, compact product bound for the Hamiltonian field, translation
chain rules, literal graph labels, constancy of the two auxiliary
projections, and exact vertical symplectic readout. Each is a direct
application of cited source theorems or elementary finite-product
calculus. There is no new varying-family elliptic estimate, boundary
regularity theorem, removal theorem, graph-area comparison, or hidden
matching hypothesis. A specialized Lean wrapper would still have to
spell out this assembly if the project later elects to add one; this
proposal is a source-backed mathematical deduction in the active proof
plan, not a new compiled-wrapper acceptance.
