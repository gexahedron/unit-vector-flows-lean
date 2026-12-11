# Independent mathematical source review

Reviewer: the independent `paper_audit` lane, separate from the proof
authors. Scope: `cylindrical-continuation-energy` on the retained original
cylindrical comparison data. This document records source review; compiler
acceptance, actual-origin type and axiom audits, and artifact verification
are separate gates.

## Decision at the reviewed source

The seven implementation modules in
`JainFirst/Unconditional/CylindricalContinuationEnergy/` implement the
required mathematical implication without adding its conclusion as a
hypothesis. At source level, the fixed-end calibration, physical area
passage, finite-endpoint uniformity and common two-direction theorem are
sound. The proof covers all original native strips, not only strips
already known to have a specified Fredholm index. It does not construct
regular parameters, compactifications, or gluing collars.

The exact code bytes reviewed are recorded in the accompanying
`source-review-hashes.json`. If implementation bytes change, this review
must be updated or supplemented for the new source. No compiler result is
claimed by this source review.

## Mathematical reconstruction

For a complete ordered endpoint pair, let `A_u` be the original
unflattened collared polygon class of an actual continuation strip. The
same original degree evaluation gives

\[
\ell(u)=\sum_e\operatorname{movingEvaluation}(A_u)(e).
\]

The established equal-end calibration says

\[
\operatorname{area}(A_u)-\operatorname{area}(A_v)
 =2\pi\bigl(\ell(u)-\ell(v)\bigr).
\]

This compares the same original full-product area character and graph
degree; it does not define a new degree from the desired equality. It is
used only when the complete endpoint paths and endpoint clocks agree.

The new physical-area argument chooses the endpoint charts from the
same retained packet before the neck, parameter and solution. For a
given solution it takes one cap record from that construction and
retains it throughout. Its late capped classes stabilize to the whole
sewn class. The existing invariant-area theorem identifies evaluation of
that exact capped class with the integral of its literal ambient chain.
The existing endpoint theorem makes the difference between this
integral and the original physical strip-plus-collar area tend to zero.
Relabelling the upper support uses only its proved equality; no cap or
map is selected again.

Write `P_n` for the physical strip area at these cuts, `B_n` for its
signed collar area, and `A_n` for the invariant capped area. The proof
has `A_n -> A` and `A_n - (P_n+B_n) -> 0`, and the actual collar estimate
gives `B_n >= -B`. The original Floer equation gives the limit `P_n -> L`
with its literal Hamiltonian end terms and curvature correction. Thus

\[
L\le A+B.
\]

No limit for the collar area is assumed. The formal signed analytic
correction has the already established bound on the same prechosen
parameter ball, uniformly for all nonnegative necks. Adding it gives
the energy bound in the area of the same sewn class.

The whole sewn class and the original unflattened collared class need
not have equal area. Their difference consists of the fixed end sewing
corrections. The implementation uses
`actualSewnWholeClass_sub_eq_original_of_endClocks` to prove that this
area defect is constant for the complete fixed-end family. One actual
reference strip is selected from the whole nonempty family, with its
neck and parameter, before the variable strip is introduced. Its
absolute defect is added once to the allowance. Empty families are
handled without positing a reference solution. Consequently

\[
E(u)\le\operatorname{area}(A_u)+B_0
\]

holds uniformly over the entire fixed-end family.

The scalar calibration theorem chooses another harmless fixed reference
in the entire carrier if it is nonempty and obtains

\[
E(u)\le2\pi\ell(u)+C_{x,y}.
\]

In the relative case this carrier is a dependent sum over every
`T >= 0`, every relative parameter in the original prescribed ball,
and every original continuation solution with the given full ends. The
reference is therefore not allowed to vary with the eventual neck or
parameter. A `max 0` makes every resulting constant nonnegative.

The two original endpoint carriers are finite by the retained
`EndMembers` construction. The new endpoint module transfers precisely
this finiteness along the original start/finish profile equalities for
both directions. It does not assume finiteness of any solution space.
A sum of the nonnegative constants over the finite ordered endpoint
pairs gives one bound before the endpoints are chosen. Finally, a sum
over the two directions and over the one-way and relative cases gives
the common constant in `exists_common_cylindrical_continuation_energy_bound`.

## Reviewed contracts by module

| Module | Review result |
| --- | --- |
| `Core.lean` | The single reference precedes the variable element; empty carriers are handled; the finite-fibre sum is legitimate because every summand is nonnegative. No solution finiteness or positivity of the abstract calibration coefficient is assumed. |
| `Endpoints.lean` | The start and finish profiles swap correctly in the two directions. Finiteness is derived from the exact retained incoming/outgoing complete chord carriers. The actual proper-stage condition `edge` not in `s` supplies the incoming case. |
| `PhysicalArea.lean` | The scalar limit lemma needs only a lower collar bound. The native lemma derives its physical area limit from the same solution's equation and cylindrical end data. |
| `PhysicalAreaRelative.lean` | The same selected chart pair, cap record, full paths and original relative family are used throughout; all `T >= 0` are included. Fixed endpoint sewing defects are absorbed once across the entire family. |
| `PhysicalAreaSelected.lean` | The same argument applies to the actual one-way family at both directions; no replacement datum or independently chosen cap family is used. |
| `Bounds.lean` | The degree is the existing `movingEvaluation` on the original collared class. The dependent carrier quantifies over the full parameter and neck ranges before reference choice. Endpoint constants are made common using the actual finite carriers. |
| `Paper.lean` | A single nonnegative constant covers both one-way directions and both relative homotopies, before complete endpoints, solutions and nonnegative neck lengths. The selected base parameters of both relative components remain unchanged. The final selected-member corollary automatically encloses the two prescribed one-way parameters and imposes no extra membership premise. |

## Parameter scope and retained data

The one-way and relative parameter balls can have different radii.
Neither is assumed compact. The relative base parameters are fixed
before the constant, as required by the original homotopy construction;
the relative perturbation varies in the prescribed ball. To specialize
the one-way conclusion to those selected base parameters, choose its
radius at least the maximum of their two norms. The final theorem
`exists_selected_cylindrical_continuation_energy_bound` does this itself:
it chooses the sum of those two norms, proves both memberships, and
specializes the joint bound. Its one-way conclusion therefore covers
the two exact selected comparison members with no new membership
hypothesis. The more general joint theorem does not assert that
arbitrary selected parameters lie in an arbitrary smaller ball.

`OriginalPacketCylindricalWeight` is the established retained packet
contract. It is not replaced by a newly selected weight inside this
proof. The original complete cap-rate and common-weight construction
supplies it at the initial packet choice. Both graph labels, original
height data, all compact coordinates, both exact comparison families,
their selected parameters, full endpoint paths and the fixed trace
radius persist in every consumer.

For a fixed graph there are finitely many required proper-stage/edge
comparison problems. The same finite-fibre lemma combines their
nonnegative constants if an enclosing consumer requires a single
constant across that finite list. The public native bound itself is
uniform for the complete original comparison at each supplied stage
and edge; it does not assert uniformity as the graph, selected datum,
or permitted parameter radius varies without bound.

## Manuscript correspondence

The argument matches the finite-cut collar calculation and uniform
curvature argument in section 3.1 of the current manuscript. Its
Hamiltonian convention is opposite to the pinned library convention;
the exact dictionary is `H_Lean = -H_paper`. Formal `input` is the
positive end and formal `output` is the negative end. The area and
energy are unchanged under this dictionary; the signed end/curvature
formula becomes exactly the manuscript formula. See
`paper-alignment.md` for the pinned declarations and the recommended
short explanatory note.

The geometric degree is the sum of `movingEvaluation`. The sum of
coefficient exponents is its negative and would use `-2*pi` in the
bound. The implementation uses the geometric degree consistently.

The corrected homotopy contract on current main has the identity at
zero neck and the same selected comparisons at the broken end. The
proof makes no assertion of an additional finite comparison face.

## Remaining acceptance boundary

`Audit.lean` is reviewed separately as the inspection harness, not as an
eighth implementation module. It discovers all declarations originating
in the seven implementation modules, including generated/private
declarations, checks the required public theorem heads and their origins,
rejects unsafe/partial/new-axiom implementation declarations, and allows
only `propext`, `Classical.choice`, and `Quot.sound` in recursively collected
axiom dependencies. It prints full elaborated declaration types and
nonproof definition bodies, with raw expression DAGs available to avoid
pretty-printer elision. The audit's private serialization machinery is
not part of any proof implementation. Review of this source does not
substitute for running it and inspecting the resulting inventory and
types against the original contract.

Fresh strict checks of the owned roots, complete actual-origin type and
axiom audits, and review of their exact receipts are still required.
This mathematical source review grants no compiler or artifact credit.
It also does not close the separate actual Fredholm-index attachment,
relative regularity, extraction, compactification or gluing actions.
