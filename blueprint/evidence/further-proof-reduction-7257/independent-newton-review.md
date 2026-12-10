# Recovered exact Newton-continuity analysis

## Status of this document

This is a reconstruction from retained pre-reset source readings and
mathematical review. It does NOT certify that the rebuilt source files
have been reread, compiled, or found unchanged. The main companion report
is `proof-reduction.md`. The root must rerun the source/metadata comparisons
before treating the reconstruction as current integration evidence.

The original review found two duplicate Open applications:

- `continuation-homotopies--composition-coherent-corrections`;
- `continuation-homotopies--end-breaking-coherent-corrections`.

Their pointwise analytic inputs remain Open wherever they were Open:
actual original uniform inverses, residual decay, nonlinear remainder,
continuous frames, source gauges, phase identities, and corrected common
joint-C0 equation control. The proposed deletion concerns the generic
Newton assembly after these inputs, not the construction of any such input.

## 1. Exact generic theorem identified before reset

Declaration:

`JainFirst.Unconditional.TrineCoherentCorrections.continuousAt_symm_sliceZero`

Source:

`JainFirst/Unconditional/TrineCoherentCorrections/Newton.lean`

Pre-reset observed SHA256:

`326861f8d2bb80dbe6d3ce306a32afea82a963bffda0f55b72b0c9817907f378`

The following is a structural description of the inspected declaration,
not an unverified claim to quote its current source verbatim. It takes:

- a topological parameter space P and a base p0;
- a fixed normed real space X and moving normed real spaces E(p);
- continuous linear equivalences g(p):X -> E(p);
- a fixed normed space Z and operator-valued readers reader(p):X -> Z;
- the exact identity `||g(p)w||=||reader(p)w||` for all p,w;
- continuity of reader at p0 and a local uniform bound on `||g(p)^(-1)||`;
- equations f(p):E(p)->Y, centre operators D(p):E(p)->Y, and right
  inverses Q(p):Y->E(p), with `D(p) Q(p)=id`;
- uniform constants B,C,r for inverse and quadratic remainder bounds;
- a finite-dimensional real phase space V and operators Lambda(p):X->V;
- `Lambda(p)(g(p)^(-1)(Q(p)y))=0` for every y;
- `Lambda(p)w=0 -> g(p)w belongs to range(Q(p))`;
- continuity of Lambda at p0 and surjectivity of Lambda(p0);
- the already selected zeros x(p), each in the closed r-ball and range
  of Q(p), with f(p)(x(p))=0 and the strict base bound `||x(p0)||<r`;
- joint continuity of `(p,w) -> f(p)(g(p)w)` at
  `(p0,g(p0)^(-1)x(p0))`.

With `0<=B`, `0<=C`, `||Q(p)||<=B`, `4 B C r<=1`, and the remainder
estimate on the original moving-space closed balls, its conclusion is

    ContinuousAt (p -> g(p)^(-1)x(p)) p0.

In particular there is NO hypothesis requiring parameter continuity of
D(p), Q(p), or a previously chosen isomorphism between the phase kernels.
The theorem constructs the necessary comparison state in the nearby
kernel using the finite-dimensional base phase map.

The pre-reset source audit recorded this theorem under accepted ordinary
coherent-family and disc-correction supporting mathematics. The existing
`TrineCoherentCorrections/Audit.lean` checked its recursive axioms.

The inspected native use was
`StageCoherentCorrections.CoherentMember.base_carried_continuousAt`, in
`JainFirst/Unconditional/StageCoherentCorrections/Continuity.lean`. It uses
the literal weighted raw-jet reader, local inverse gauge bound, same chosen
zeros, original pulled phase, and joint equation continuity. This confirms
that the abstract theorem already addresses the nonisometric moving-source
and varying-phase features relevant here.

## 2. Pointwise existence and the quantitative bound

Declaration:

`JainFirst.StripGluing.exists_unique_zero_in_slice`

Source: `JainFirst/StripGluingNewton.lean`

Pre-reset observed SHA256:

`f16b2bd9173685b23d83acf3a2965fa7f1987295458cbb8afb659b16ae20fdf4`

The original derivative D and right inverse Q obey DQ=id and `||Q||<=M`.
Let N(x)=F(x)-F(0)-Dx. On the original closed r-ball assume

    ||N(x)-N(y)|| <= L (||x||+||y||) ||x-y||.

Choose `4 M L r<=1` and `M ||F(0)||<=r/2`. The frozen Newton map

    T(x)=-Q(F(0)+N(x))

preserves the closed r-ball in range(Q) and contracts there with constant
at most one half. Its unique fixed point is the unique zero in that same
ball and range, and satisfies `||x||<=2 M ||F(0)||`.

For comparison with any other point z in that same original ball and
range, the identity QDz=z gives

    ||x-z|| <= (1/2)||x-z|| + M ||F(z)||,

hence `||x-z||<=2 M ||F(z)||`. This is the estimate used for parameter
continuity. It needs no continuity of Q because each estimate is made
at one original parameter using the same uniform M.

## 3. Material hypothesis map for composition

| Abstract input | Original composition input |
| --- | --- |
| parameter p | the original neck tau in its retained ray, locally restricted around a base a |
| E(p) | the original weight-delta completed state source of F_(b,tau) |
| Y | the original retained L4 target realization with its original measure and norm |
| g(p) | the already chosen original source gauge from the source at a |
| reader(p) | the literal completed weighted raw-jet reader of that gauge |
| norm-reader identity | inherited norm identity of the original weighted source in its raw-jet ambient space |
| reader continuity and inverse bound | original continuous source-gauge coefficient package and its existing operator-reader consequences |
| D(p) | derivative of the actual restored equation at zero, with tau fixed |
| Q(p) | inverse from composition-uniform-inverse, with its given uniform M |
| range(Q(p)) | the entire original source, because D(p) is an isomorphism |
| V and Lambda | the zero vector space and zero map; surjectivity onto V is automatic |
| original quadratic bound | composition-nonlinear-remainder, on its original weight-delta ball |
| defect decay | composition-preglue-error for the physical residual offset |
| x(p) | the single original family selected by pointwise Newton |
| strict base interior | one common later threshold and the exponential zero bound |
| joint C0 at the selected zero | the openly corrected common-domain composition equation-continuity action |

The abstract theorem is applied separately at each base, on the original
relative neighbourhood inside the admitted ray. It proves continuity of
the same globally selected family at every base, including the initial
endpoint relative to that ray. Nothing is reselected at different bases.

## 4. Material hypothesis map for end breaking

| Abstract input | Original end-breaking input |
| --- | --- |
| parameter p | the original physical gluing neck R |
| E(p) | X_(e,R) x R with the SAME original sigma displacement and product norm |
| original coordinate domain | the retained state region and original interval (-eta_e,eta_e), with tau0+sigma>0 |
| Y | the original retained L4 target realization and original norm |
| g(p) | the original state-source gauge extended by identity on sigma |
| reader(p) | original completed weighted raw jets paired with the unchanged sigma coordinate |
| reader continuity and inverse bound | the explicitly specified bounded-function topology of all six gauge coefficient profiles |
| D(p) | full original derivative in (x,sigma) at (0,0), after the already required moving-boundary trivialization |
| Q(p) | inverse of D(p) restricted to K_R x R, included into the whole E(p) |
| range(Q(p)) | exactly K_R x R, from the original sliced isomorphism |
| V | R |
| Lambda(p)(y,sigma) | lambda_R(g_R y), ignoring sigma |
| continuity of Lambda | dual-norm continuity explicitly required by the retained physical phase-slice action |
| surjectivity at base | the original lambda_a is nonzero, hence onto R |
| two range conditions | range(Q_R)=K_R x R and K_R=ker(lambda_R) |
| original quadratic bound | end-breaking-nonlinear-remainder on the original JOINT state/sigma ball |
| defect decay | end-breaking-preglue-error at the actual physical preglue |
| x(p) | the one original family of joint zeros (x_(e,R),sigma_(e,R)) |
| strict base interior | one common threshold and the exponential bound on the joint norm |
| joint C0 at the selected zero | the openly corrected common-domain JOINT equation-continuity action |

The original source gauge need not preserve K_R. Requiring it to do so
would add an unnecessary construction. The generic theorem handles the
moving phase on the fixed base source. The physical phase choice itself
is never changed, and sigma is never phase-normalized.

## 5. Radius order and the actual uniformity correction

The equation-continuity producer must provide a positive rho independent
of configuration and base neck, before selecting Newton zeros. Its
pulled equation is jointly ContinuousOn J_a x closedBall(0,rho) after
restricting the SAME source gauge near a. Every image state must remain
inside the original coordinate region, including the original sigma
interval for end breaking.

Do not silently identify the pulled rho-ball with the whole original
nonlinear ball: the source gauge is not an isometry. Its original raw-jet
reader is continuous and its value at the base is the identity reader.
Restrict the original neighbourhood so the source operator norm is at
most2, and take rho at most half the original nonlinear radius. This is
enough for the common pulled ball to stay within the original coordinate
region. The same argument applies to the product with the identity on
sigma. No norms are changed.

Choose the common Newton r strictly smaller than rho and the original
nonlinear radius, with the contraction margin. Then raise the common
neck threshold until all zeros have norm at most r/2. At the base,
g_a=id and `||x_a||<rho`, so `(a,x_a)` is an interior point of the pulled
closed ball relative to the parameter ray. Continuity on that product
therefore supplies the ambient `ContinuousAt` needed by the generic
theorem.

The old statement, which gave only some radius rho_a after the base a
was fixed, did not imply this. A function rho_a can decay faster than
the known exponential zero bound. Merely increasing the neck threshold
does not repair that quantifier order. The common-domain correction is
an honest changed contract and must be displayed in the ledger.

State derivatives need not be continuous in the neck. Their existence
and the uniform nonlinear estimate stay with the original state equation
and nonlinear producers. Dropping the unnecessary derivative continuity
is an actual reduction in analytic strength, while the domain correction
makes the necessary C0 control explicit.

## 6. Exact third correction: topology of end source gauges

The original end-breaking source-identification statement did not specify
the norm topology in its phrase "coefficient fields and first derivatives
continuous in R". To use the already formalized weighted gauge API it
must explicitly retain:

1. forward coefficient fields continuous in bounded-function norm;
2. inverse coefficient fields continuous in that norm;
3. longitudinal and transverse first derivatives of each of those two
   fields continuous in the same norm.

These are six profiles in total. The original source trace planes,
weight, source equivalences and identity-at-base conditions stay fixed.
`TrineSpatialGluingGaugeFamilyOperators` provides operator-norm continuity
of the actual forward raw-jet reader, with the corresponding inverse
reader. The retained gauge continuity consequences supply local bounds
for inverse source norms. The original gauge construction stays Open.

The composition source-identification action already explicitly required
bounded-function continuity of its coefficient fields and first
derivatives. The reviewed integration made only the three stated
corrections, not an additional composition-source action change.

## 7. Exact workload and witness preservation

The adopted route removes two Open selector applications and adds no
Open action. It changes three retained Open statements explicitly and
keeps their statuses unchanged. All PDE inverses, physical defects,
moving-boundary trivializations, nonlinear estimates, phase formulas and
source/gauge constructions remain as real producer obligations.

Every downstream smooth recovery, finite-energy, jet, class, index,
native-continuity and collar action uses the SAME once-selected zero
family. The retained witness should be defined once by the generic
deduction and named in the records, so replacing dependency edges does
not allow consumers to choose incompatible families. Later threshold
restrictions only restrict this family.

No proof of physical tube continuity is inferred from equation-value
continuity. No bound on a small strong ball proves regional C0-value
uniqueness. No fixed-datum recentered coefficient index is silently
identified with the original H atlas. Those three distinctions explain
why the corresponding H native-continuity, regional uniqueness and
recovered-index actions remain in the active proof.

## 8. Required post-reset checks

Before final publication, reread the exact two generic declarations and
their existing audit entries, compare the actual source/gauge and phase
contracts with the hypothesis tables, verify all three before/after
corrections, and check that downstream consumers retain one common
family. Verify current graph counts and acyclicity on the rebuilt current
main. This reconstructed report asserts none of those post-reset checks.
