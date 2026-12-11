# Independent original-contract review: relative-family bubble extraction

## Verdict and verification boundary

**PASS — the complete original `continuation-homotopies--parameter-bubble-extraction` is a mathematical deduction from the existing accepted generic results and the exact local family identities.** The argument supplies actual rescalings, a nonconstant physical sphere or disc, the original frozen almost complex structure, and either actual boundary label. No further independent analytic construction or estimate is being hidden as a premise.

This verdict supports retiring that independent action in the proof plan. It does **not** assert that a new homotopy-specific Lean wrapper has compiled, that a full bubble tree has been constructed, or that its total energy, relative class or index has been computed. All original unproved suppliers and downstream conservation, index-loss and bubble-exclusion tasks remain outside this deduction.

The original action was read in full, including its fixed complete chords, all proper stages including the empty stage, both directions, the fixed selected relative parameter and the complete list of limiting data. The original source-record hash is `d89571d1f4d9f42434afe197ab8e673bd5541b5aad8a381c9bf02f186222d850`. The review made no active source, manuscript or blueprint edits.

## Exact local problem and exhaustion of regimes

The previously reviewed parameter classification applies to the supplied sequence before rescaling. With finite neck limit, a bounded shift gives the actual smooth neck family, including neck zero; an escaping shift gives an exact exterior datum on every fixed window. With infinite neck, the left and right offsets are `a_n+tau_n` and `a_n-tau_n`. A finite limit of either gives the appropriate affine family at `relativeScale(tau_n)`, with the original relative perturbation retained before passage to zero. If both offsets escape, their difference `2*tau_n` leaves precisely the two exteriors or the middle region. The relevant lower-track identities hold in all of these cases.

These are eventual **local identities**, sufficient on any preassigned bounded window. The argument does not assert that a translated original strip solves a single fixed equation on the whole strip. Each subsequence retains the original maps, complete end paths, selected comparisons and relative parameter. The limit source coordinate is `q0=z0+(b,0)` when a finite source offset remains. This is the correct point at which to freeze the corresponding original limiting datum.

The construction

`w_n(z)=((p_n,0),G_(p_n)^(-1)(z+(b_n,0),v_n(z)))`

is holomorphic for one fixed `frozenFamilyStructure (gaugedGraphFamily ...)` on the local window. The parameter is a constant real auxiliary coordinate; the shift belongs to the source graph coordinate. The auxiliary imaginary coordinate is zero at **both** edges. The labels are therefore the real parameter axis times the lower or upper source line times the original fixed physical lower or upper brane. No upper auxiliary-height-one wrapper is used.

The compact parameter/source carriers and the original physical confinement give a compact graph carrier. Uniform graph taming supplies one product form with a sufficiently large source-plane coefficient on an open neighbourhood of that carrier; the auxiliary area coefficient is one. Applying the product-label theorem twice supplies actual closed Lagrangian embeddings. The original ambient inclusion, with the two source-plane identities, supplies the isometric immersion. These match the hypotheses of `exists_rescaled_graph_case` exactly.

## Concentration really supplies normalized graph rescalings

The fixed-datum concentration wrapper is not misapplied. Its generic ingredients give the required implication directly. On the compact physical carrier the form is bounded by the product of embedded tangent norms. `SmoothFamily.hamiltonian` is jointly smooth in the real parameter, source and physical point. The already used Hamiltonian-vector-field regularity theorem accepts that finite product as its parameter base, so compactness bounds the actual embedded Hamiltonian field uniformly. This gives

`0 <= e_n <= C0*d_n*(d_n+B0)`.

`exists_uniform_parameter_readback` gives `d_n <= B1*D_n`, where `D_n` is the derivative norm of the actual embedded graph. Its hypotheses concern arbitrary smooth raw maps and pointwise compact-carrier membership. Apply it to `v_n(.-(b_n,0))` at `z+(b_n,0)`; translation has derivative the identity. Adding the constant auxiliary coordinate does not increase this derivative norm. Hence any uniform upper bound for `D_n` supplies a uniform upper bound for the original density `e_n`.

I independently fetched and read the complete pinned external file `TauCeti/MeasureTheory/Integral/EnergyConcentration.lean`. Its `exists_strictMono_tendsto_atTop_of_forall_eventually_le_setIntegral_ball` quantifies over arbitrary densities and arbitrary controlling functions. It needs no fixed equation or varying-family extension. Applied on a fixed local source window, it produces a strict original subsequence and actual source points tending to the specified concentration point, with graph derivative tending to infinity. The original positive threshold is unchanged. The two strip edges have measure zero, so the closed-strip concentration premise is the same mass statement on the open strip; restricting further to the local window preserves it by positivity and smaller balls.

Real-product and complex source coordinates are related by a fixed continuous linear equivalence. Derivative blow-up therefore transfers by fixed norm bounds; no equality of max-norm and Euclidean balls is needed. The standard Lebesgue coordinate equality retains the density integral. The graph derivative is continuous on the closed strip because the original raw maps and the gauges are smooth there. `exists_normalized_strip_scales` thus gives the actual Hofer centres, positive scales tending to zero, expanding radii and exact derivative normalization. All refinements restrict those same maps, centres and scales.

## Generic rescaling supplies every source geometry

The checked signature of `exists_rescaled_graph_case` assumes equations, traces and confinement only eventually on `complexStrip intersect ball z0 1`. The exact local family identities can be read on a window containing this ball. The theorem supplies a plane limit when both rescaled boundary distances diverge, a closed half-plane limit on the lower label when the lower distance stays finite, or a closed half-plane limit on the upper label when the upper distance stays finite.

The upper affine rescaling has negative real scale. It is a complex-linear rotation and dilation, not complex conjugation. Its area Jacobian is the same positive square. Smooth closed-edge convergence and all chart jets in both half-plane cases are already outputs of the generic theorem; they are not an assumed moving-boundary elliptic estimate.

The auxiliary parameter projection is constant before rescaling. The source projection of each rescaled map is its affine source point plus the bounded offset. Its derivative tends to zero as the scale tends to zero. Their limits are respectively `(p,0)` and `q0`. Consequently any nonzero normalized derivative of the limit must lie in the physical fibre. More intrinsically, if the physical forward readout were constant, the constant parameter and source projections and injectivity of `G_p` would make the entire graph constant, contradicting the normalized derivative. This rules out a spurious bubble produced solely by an auxiliary graph direction, including when the normalization point lies on a half-plane boundary.

## Finite area is established for the physical bubble

`exists_uniform_family_graph_density_le` applies to the **chosen** graph product form, any smooth family member and a raw map satisfying the equation only at the point being estimated. It gives a uniform local upper bound `CE*(1+e_n)`. Tameness supplies nonnegativity. The constant auxiliary coordinate adds zero area by `frozenFamilyLift_density`. On a fixed bounded neighbourhood `U0`, the graph mass is therefore at most `CE*(area(U0)+B)`, with the original total native energy bound `B`.

Extending the graph density by zero outside `U0` gives nonnegative integrable densities on the complex plane. The rescaled windows eventually lie inside `U0` pointwise in the plane case and almost everywhere in the half-plane case. The latter is exactly the strength required by `rescaled_signed_window_mass_le`, so no artificial premise about prelimit density on the diameter is introduced. Actual first-jet convergence, smoothness of the fixed form and the affine chain rule give convergence of the rescaled densities. For the half-plane integral it suffices to use this on its open interior, where within-source derivatives equal ordinary derivatives; the boundary is null. The generic Fatou results provide finite limit graph area.

This is not yet a claim that prelimit graph area equals native energy. The exact equality needed at the limit is separately justified: both auxiliary and source derivatives vanish, and the forward gauge on the fixed source fibre is the original planar shear. `planarGaugeMotion_preserves_native_form`, together with the vertical derivative identity, therefore gives equality between the physical pullback form and the limit graph pullback form. Thus the extracted physical map has finite area. No inverse-energy readout, non-symplectic projection, or Hamiltonian error is omitted.

## Original frozen equation, labels and compactification

Projecting `frozenFamilyStructure_apply` removes the constant auxiliary coordinate. `frozen_physical_equation_of_graph` then applies with the actual diffeomorphism `G_p`, actual family datum `D_p` and constant source `q0`. It proves the physical equation for `D_p.complexStructure.freezeSmooth q0`; it allows a nonzero Hamiltonian, whose horizontal terms vanish because the source derivative is zero. `continuation_frozen_tame` supplies tameness of this precise structure.

The forward readout of the original rescaled sequence lies in the original compact target. Continuity and closedness therefore confine the physical limit to that same compact set. At the lower boundary, `planarGaugeMotion_lower_image` identifies the label with the original brane at the exact frozen clock and source point. The smooth interpolated profile is an input to the existing `lowerBrane` proper Lagrangian embedding theorem, with the same original compact factor. At the upper boundary the taper vanishes and the original upper brane is unchanged. These arguments preserve the complete lower or upper label, not a local model or a point of an endpoint chord.

The confined plane-to-sphere and half-plane-to-disc removal theorems now receive all their hypotheses: the original closed nondegenerate form, the exact frozen tame structure, smooth holomorphicity, finite physical area, compact confinement and the actual closed Lagrangian embedding in the disc case. They retain the same physical affine limit through the sphere inclusion or Cayley transform, so nonconstancy survives compactification. This proves precisely the extraction-only contract.

## Independent source and provenance checks

All 45 donor files match their recorded SHA-256 values and the baseline `955a0083379ff33fa7b0405ab27ae731784b13f3`. The fixed-continuation acceptance record was independently fetched and read; it identifies verified source `8ba477c69b4a9a16a9911f3aa651f0b89b4c01d8` and the accepted cylindrical all-site extraction root. A fresh import-closure scan found 2,694 project modules and no missing local source. The relevant generic rescaling, area and removal donors are unchanged from that accepted source and lie in its closure.

The relative-data and track files are unchanged at that older source but are outside the fixed-bubble root's closure; this is expected because that root does not discuss the relative family. Every one of the 15 inspected donors outside that closure is instead unchanged from accepted homotopy-small-energy source `0993efcbd2c0ee1918477c676b6c6db4fd7bb5b6` and lies in the 1,175-module closure of `SelectedGradient`. This covers all 45 sources without mistaking mere presence on main for acceptance.

The independently fetched external file at pinned TauCeti revision `aa3cfad1274c06cff25f2b58848498b3c3f68d0f` has SHA-256 `b541fe3d95a0a107a9585b9ace7f044a7fcb9caf7314e3a538b9bb81ac3c62e9`, matching the primary review. No dependency upgrade is used. Detailed source checks are in `independent-source-checks.json`; the final primary-review binding is in `bubble-extraction-independent-review.json`.

Ordinary application assembly remains if a specialized Lean wrapper is later desired. The substantial rescaling compactness, closed-boundary regularity, graph-energy domination, symplectic readout and removal results are already formalized; no separate varying-family analytic theorem remains to be constructed for this action.
