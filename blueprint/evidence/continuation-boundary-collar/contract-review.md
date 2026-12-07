# Actual continuation boundary collar: contract and manuscript review

**Status: exact constructor source accepted; the original selected-data action remains Open.**
This record does not change a blueprint status. The reviewed implementation anchor is
`6f91520121519abbf385ad5e33dcdc21fa4187da`.
The final strict compiler and independent artifact reviews passed; their exact identities are recorded below.

## Original action

The owned action is `cylindrical-continuation-energy--fixed-boundary-collar`:

> Construct the required boundary collar in the full actual product so that the moving strip has the specified fixed Lagrangian boundary.

Its original selected-data conditions retain the same comparison family/member,
the actual relative homotopy, the full ordered endpoint paths, and the original
lower and upper supports. The noncompact lower cylinder is a coefficient support;
the fixed boundary must be the previously constructed genuine Lagrangian.
Endpoint caps, the collared relative class, the Maslov/index comparison, and the
whole continuation energy estimate remain distinct actions.

The relevant manuscript is
[§3.1 of the paper](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex),
especially the collar construction and `eq:planar-collar-area`.
No change to that paragraph is justified by this review.

## Literal map and original data

Write the original lower boundary as
$$
 b(s)=(x(s)+i\sigma_{\rho(s)}(x(s)),q(s)),
 \qquad
 \sigma_r(x)=\sigma_0(x)+r(\sigma_1(x)-\sigma_0(x)),
$$
where $q(s)$ includes both selected-edge sphere coordinates and every remaining
sphere coordinate. The implementation uses
$$
 C(s,t)=\bigl(x(s)+i\sigma_{t\rho(s)}(x(s)),q(s)\bigr).
$$
Thus every compact coordinate is unchanged. Membership of the original boundary
in its actual moving graph proves $C(s,1)=b(s)$, as equality of the complete
ambient point. At $t=0$, the same point belongs to the fixed graph times the
same compact lower support. The selected and relative adapters identify that
support with the already constructed lower brane.

`selectedCollar` uses the original
`NativeCylindricalSelectedComparison.Family`, its original parameter,
datum, full input/output chords, and either direction. `relativeCollar`
uses the literal
`translatedData Kfirst.family Ksecond.family bfirst bsecond T c`.
Both selected families and both selected parameters are retained. The source does
not substitute the separate central-only perturbation model.

Continuity is proved on the compactified parameter interval. Smoothness is proved
in physical coordinates on the entire band. Smoothness at compactified infinity
is not added as a hypothesis.

## Sewing and complete endpoint paths

The construction gives a continuous collared square. Its lower half is exactly
the new band, and its upper half contains the complete original strip. The
original upper boundary is retained. The theorems
`exists_selectedCollaredSquare` and `exists_relativeCollaredSquare`
include the literal original-map readback and both full original chord paths on
that upper half.

The whole sewn end path includes an added collar segment on its lower half.
Consequently, a statement that the *entire sewn end path* equals the original
chord would be false in general. The formulas
`nativeCollar_atInput` and `nativeCollar_atOutput`
specify these added paths from the original endpoint values and clock.
They are the intended handoff to the endpoint-cap construction.

No smoothness across the joining seam is asserted. The pieces are smooth in
physical coordinates and the joined square is continuous. The existing polygon
class mechanism uses continuous singular chains; smooth finite-cut pieces can be
used for area evaluation after the separate cap, chain-cancellation, and
representation obligations are established.

## Actual full-product area

The density is evaluated in the literal native product two-form, on actual
manifold derivatives of this same map:
$$
 \Omega_{C(s,t)}\bigl(dC(1,0),dC(0,1)\bigr).
$$
The compact components have zero derivative in the collar direction.
The product-form evaluation therefore reduces to the planar determinant:
$$
 C^*\Omega=x'(s)\rho(s)(\sigma_1-\sigma_0)(x(s))\,ds\wedge dt.
$$
This equality is proved; it is not supplied as area data.

The general zero-transverse-derivative lemma works for charted spaces. In its
area application, the entire band is proved smooth, so the cancellation does not
rely on the convention assigning zero to a nonexistent derivative.
The existing planar integration theorem has the required $C^1$ hypotheses.
On every ordered finite cut it gives, for $F'=\sigma_1-\sigma_0$,
$$
 \int_{[a,b]\times[0,1]}C^*\Omega
 =\rho(b)F(x(b))-\rho(a)F(x(a))
   -\int_a^b\rho'(s)F(x(s))\,ds.
$$

For a positive bound $M$ on $|F|$ in the common horizontal window, the
endpoint terms contribute at most $2M$. The selected one-way clocks have
variation at most one, giving $3M$. The relative clock
$$
 \rho_T(s)=\eta(s+T)-\eta(s-T)
$$
and its complement $1-\rho_T$ both have variation at most two, giving $4M$
for every $T\ge0$. Treating both clocks is necessary for the two ordered
comparison directions.

The actual selected and relative area theorems discharge the horizontal window
from the existing confinement results for the same strip. One positive allowance
is chosen before the original comparison families, their retained parameters,
both directions, every nonnegative neck, relative parameters, full endpoint
chords, solution, and ordered finite cut. No extra window or area premise is
imposed on the actual solution.

These statements bound the **absolute value of signed symplectic area on every
finite cut**. They do not prove an integral of absolute area density, existence
of the whole infinite-strip area limit, the continuation energy bound, or a
collared-class/Maslov identity.

## Main declaration map

All declarations are in `JainFirst.Pairwise.NativeContinuationBoundaryCollar`.

| Obligation | Declarations |
| --- | --- |
| Complete band, seam and fixed side | `collar`, `collar_one`, `collar_zero_mem` |
| Literal native strip and end readbacks | `nativeCollar`, `physicalCollar_eq_native`, `nativeCollar_atInput`, `nativeCollar_atOutput` |
| Full continuous sewn square | `exists_nativeCollaredSquare`, `exists_selectedCollaredSquare`, `exists_relativeCollaredSquare` |
| Actual manifold density and endpoint formula | `fullAreaDensity_eq_planar`, `fullArea_eq_endpoint_correction`, `physicalCollar_areaDensity` |
| Same selected comparison area | `selectedCollarArea_eq_fullArea`, `exists_uniform_selectedCollar_area_bound` |
| Same translated relative-family area | `relativeCollarArea_eq_fullArea`, `exists_uniform_actualRelativeCollar_area_bound` |

## Acceptance and dependency boundary

Strict run `47818700065` and the independent evidence consumer accepted all ten
roots, all 145 originating declarations (including 9 private declarations), and
the exact 84 required public heads: 69 theorems and 15 definitions. Recursive
axioms are restricted to `propext`, `Classical.choice`, and `Quot.sound`.
The actual compiler source is union `9ef05c01a9d3dcfee0b09093d1a284352b430094`;
the implementation anchor is `6f91520121519abbf385ad5e33dcdc21fa4187da`.
Source and both accepted independent reviews were merged in PR #71 at
`17dbabc5ce77aa614104e1b8e6ead3d6988b6cfa`.

The exact relative-family sources were published through PR #79, and their
reserved manuscript/evidence follow-up was published through PR #74 at
`9265bf9141a8b74b397ac4162633703f6846ba26`. That publication is complete.
The owning lane retained the original broader parameter-data action as Open:
its extra finite selected-K faces have not been proved or removed. The actual
inverse-family constructors have identity at zero neck and the same selected
comparisons at the broken infinite-neck limits.

The collar's original selected-data action likewise remains **Open**, preserving
its original statement, assumptions, prerequisites and selected witnesses.
The earlier reviewed Conditional proposal remains unapplied. A later change must
identify the required original family with the exact constructor treated here,
or attach the proved geometric machinery to the actual extended family. It must
retain the same selected parameters and all required faces. Regular selection,
endpoint caps, class/Maslov comparison and full energy remain separate.

See [acceptance.json](acceptance.json), [the current status boundary](status-boundary.json)
and [the current paper/contract readback](current-paper-scope-readback.json).
