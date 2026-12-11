# Independent disc-gluing reconciliation review

Reviewed 11 December 2026. Read-only source review; no Lean compilation, new
inverse construction, or accepted local-trine obstruction theorem is claimed.
Remote recovery branch inspected: `origin/codex/substantive-simplification-20261211-3f702`,
head `c217972ad`. That head adds seven evidence files; its manuscript still has
the old uniform-inverse argument. The useful quantitative calculation is in
`blueprint/evidence/substantive-simplification-3f702/local_trine_inverse_review.md`.

## Verdict

The proposed condition `M_epsilon^2 sqrt(epsilon) -> 0` is a valid sufficient
Newton-existence condition in the original retained measured norms. It is not
an established upper bound for the actual inverse. It does not imply converse
gluing or coverage. An explicit, separate Open quantitative-entry obligation
is necessary for the proposed absorption proof of coverage. The recovered
report makes this distinction honestly; the actual paper and graph still need
to be reconciled with it.

Do not promote the inverse, normalized sequence construction, quantitative
entry, complete disc gluing, or coverage on this calculation. No new Lean
application wrapper was checked here. A manuscript deduction from accepted
generic estimates must be described as a mathematical deduction with its
unproved geometric inputs visible.

## Exact existing inputs and norm scope

All shortened Lean paths below are under
`JainFirst/Unconditional/DiscNonlinear/`.

1. `RetainedJointOriginalDiscWMeasuredCentreProfile.lean:84`,
   `RetainedJointOriginalUniformFrames.exists_joint_measured_disc_centre_profile`,
   gives the actual equation at zero a common bound of the form
   `C exp(delta (|node|+1/4)) sqrt(epsilon)`. Fix the finite assignment of
   attaching nodes first. Then take a finite maximum to obtain an `A > 0`
   common to the same complete local-S carrier. No bound before arbitrary
   unbounded nodes follows.
2. `RetainedJointOriginalDiscWMeasuredSourceBallRemainder.lean:59`,
   `exists_actual_uniform_measured_quadratic_remainder_on_source_ball`, gives
   one positive radius `rho0` whose closed ball lies in each actual coordinate
   region and a uniform remainder bound
   `||N(u)-N(v)|| <= L (||u||+||v||)||u-v||`, with `L=2*K*B` in the
   source theorem. The source and target are exactly the measured conformal
   source and target of `W.trineMeasured`, including their retained weight,
   frame and trace planes.
3. `RetainedJointOriginalDiscWMeasuredRemainder.lean:42`,
   `exists_actual_uniform_measured_value_remainder`, gives
   `||N(u)-N(v)|| <= K ((||Vu||+||Vv||)||u-v||
                       + ||V(u-v)|| (||u||+||v||))`
   for states in the actual coordinate region whose actual coordinate values
   remain in its stated physical ball. In particular
   `||N(y)|| <= 2 K ||Vy|| ||y||` when `v=0`. This is not a bound for
   arbitrary off-region states.
4. Existing global preglue closeness and exact inverse tube coordinates give
   regional source states and `||Vy_m|| -> 0` for an approaching normalized
   native sequence. They do not give a rate relative to an unbounded inverse.

Use the inherited norm on the normalized subspace. An inverse of the
restricted derivative is included into the original whole source by its
norm-nonincreasing inclusion. No new norm, scale-uniform source equivalence,
or isometric weighted translation is available merely from this restriction.

## Newton calculation

For every retained face and sufficiently small positive scale, suppose
`D_epsilon|K_epsilon` is an isomorphism onto the original target, with inverse
`Q_epsilon` included into the original source. Let `Mbar_epsilon >= 1` bound
its norm, uniformly over the complete finite carrier after the fixed node
assignment. Suppose

    Mbar_epsilon^2 sqrt(epsilon) -> 0.

Write `e_epsilon=||F_epsilon(0)|| <= A sqrt(epsilon)` and take the positive
radius

    r_epsilon = 2 A Mbar_epsilon sqrt(epsilon).

Using the majorant instead of `2 Mbar_epsilon e_epsilon` avoids a zero-radius
ball at a scale where the actual residual vanishes. It also provides one
radius for the carrier. Eventually `r_epsilon < rho0` and

    4 L A Mbar_epsilon^2 sqrt(epsilon) < 1/2.

On the closed `r_epsilon` ball in the exact closed slice, the Newton map

    T(u) = -Q_epsilon F_epsilon(0) - Q_epsilon N_epsilon(u)

has Lipschitz constant at most `2 L Mbar_epsilon r_epsilon < 1/2` and

    ||T(u)|| <= A Mbar_epsilon sqrt(epsilon)
                 + L Mbar_epsilon r_epsilon^2 < r_epsilon.

It therefore has one fixed point in that ball. The resulting zero satisfies
`||x_epsilon|| <= 2 Mbar_epsilon e_epsilon <= r_epsilon`, and tends to zero
in the original source norm. Its actual tube values tend to zero by the
uniform physical-value reader. Existing same-regional-zero readback,
regularity and finite-energy results can apply to this same zero.

Polylogarithmic inverse growth satisfies the condition. A bound
`Mbar_epsilon=O(epsilon^(-alpha))` suffices for `alpha<1/4`. A logarithmic
lower obstruction is compatible with such an upper bound but supplies no
upper bound. At exponent `alpha=1/4`, the existing residual estimate alone
does not yield a vanishing contraction product.

Uniqueness here concerns the shrinking Newton ball, not every zero in a
fixed positive source ball. Positive-scale continuity must keep the original
source/target identifications and physical normalizations. Require the exact
transported inverse family to be continuous at every positive base scale.
For an economical parameter-dependent contraction proof, choose a locally
continuous positive majorant Mbar there, or explicitly give the local strict
contraction/uniqueness argument; do not infer continuity from unrelated
pointwise choices. No continuity at epsilon zero is asserted.

## Separate coverage requirement

Let the *same* normalization and inverse family be fixed once. For every
original native sequence FullConverging to a designated local-S face, retain
the normalization action's translations, scales `epsilon_m -> 0`, marked
representative, full ends and attaching-node assignment. Existing inverse
tube coordinates produce a state `y_m` of the same original equation.
Normalization must imply `y_m in K_epsilon_m`; literal PDE readback must give
`F_epsilon_m(y_m)=0`. Their regional and physical-ball membership remain
explicit requirements until supplied by the existing closeness statements.

A sufficient additional geometric conclusion is

    Mbar_epsilon_m ||V_epsilon_m y_m|| -> 0.

This must be a separate Open action. If preferred, its statement can give a
positive rate `q(epsilon)` with `Mbar_epsilon q(epsilon)->0` and the bound
`||V_epsilon_m y_m||<=q(epsilon_m)` eventually. Either formulation is
stronger than existing qualitative C0 convergence. For example,
`Mbar=|log epsilon|` and `||Vy||=|log epsilon|^(-1/2)` satisfy qualitative
convergence and fail the required product limit.

Eventually `2 K Mbar_epsilon_m ||V y_m|| < 1/2`. Since `y_m` lies in the
slice and is an actual zero,

    ||y_m|| <= Mbar_epsilon_m e_epsilon_m
                 + 2 K Mbar_epsilon_m ||V y_m|| ||y_m||,

so `||y_m|| <= 2 Mbar_epsilon_m e_epsilon_m <= r_epsilon_m`. Newton
uniqueness identifies it with the previously selected correction, at those
same scales. Since the retained scales tend to zero, this proves the needed
arbitrary-small-scale same-family representation *conditional on* the
quantitative-entry conclusion and the other original geometric inputs.

Do not silently replace the full coverage action by this rate premise or
state coverage as proved. The premise must be visible to its consumer and
to the theorem's qualifications. Keep the existing normalization action;
choosing a different sequence after obtaining a rate would lose the shared
selected witnesses.

## Recommended active contracts

**Replacement inverse action (Open):** For the same originally selected
local datum `S=F.data aL`, retained `W`, original weight and complete original
face carrier, after fixing the finite assignment of attaching nodes,
construct one family of physical position/scale normalizations with exact
closed kernels `K_f,epsilon` such that the actual derivative restricted to
that kernel is an isomorphism onto the original measured target. Its included
inverse has a common scale-dependent bound `Mbar(epsilon)>=1` with
`Mbar(epsilon)^2 sqrt(epsilon)->0`; retain that one normalization, inverse
and bound family for every subsequent use. In the retained local source and
target identifications, the normalizations and inverse family are continuous
at every positive base scale. No change of norm or datum is allowed.

**Quantitative entry action (Open):** Every sequence of original native
strips FullConverging to a designated face, in the same normalization's
retained translations and scales from the existing normalization action,
has exact regional sliced coordinates `y_m` satisfying
`Mbar(epsilon_m)||V_epsilon_m y_m|| -> 0`.

The first action selects one inverse/normalization family; its continuity
is a property of that very selection, not a second selection. The second
action states one additional analytic rate. Their existing upstream
construction and convergence hypotheses should be named in the records and
their dependencies, not added as unexplained assumptions.

Preserve the previous uniform inverse record outside the active graph with
its full original contract and provenance. This is a changed sufficient
route, not completion of the old uniform contract. The rate action adds an
honest unfinished obligation; no numerical reduction should be claimed for
this disc repair alone.

## Manuscript changes required

- Qualify the abstract and main theorem so they visibly retain the two
  unproved geometric disc inputs and all other original open constructions.
  Do not describe the actual upper bound or the quantitative rate as proved.
- Replace the disc reuse of uniform Newton constants (currently about
  lines 1244--1300) by the scale-dependent calculation above. The uniform
  continuation/broken-strip arguments can retain their own uniform constants.
- Replace the disc class estimate's assertion that `M` is independent of
  epsilon (currently line 1436) by `Mbar(epsilon)` and the proven consequence
  `Mbar(epsilon)sqrt(epsilon)->0`. The other fixed point-evaluation/tube
  constants can remain uniform when their original sources supply them.
- At converse gluing, explicitly use the new quantitative-entry premise
  before absorption, identify the resulting zero with the same correction,
  and only then assert the coverage used by the proper-ray collar argument
  (currently about line 1596).
- Preserve positive-scale continuity, full original norms, boundaries,
  chords, classes, node assignment and selected physical representatives.

## Obstruction statement must remain scoped

`DiscSpliceCutoffLongNeckOrdinaryWInverseAudit.lean:48` proves no uniform
bound for `W.ordinaryMeasured` on an existing ordinary face with nonempty
dart set. Its comment at lines 8--11 expressly does not rule out a different
consistent gluing choice or geometric gluing in general. It does not itself
instantiate the active local-S construction.

`DiscSpliceCutoffLongNeckMeasuredRow.lean:47` is generic and could extend the
obstruction to the selected local-S row only after actual coefficient and
boundary-plane freezing estimates, the exact row identity, and its numerical
hypotheses are supplied. The recovered report describes those adapters as
unproved, which is correct. A normalization restriction cannot evade a
whole-source no-uniform-inverse theorem in the same inherited norm *once*
that theorem is actually established for the same row. Do not remove that
qualification.
