# Independent review: same-gauge native phase attachment

## Source pin and scope

Reviewed source commit: 795a57416c44c454a8430477b52cdc5dda56e521  
Reviewed tree: c491e00af8879a8bfe7612341c0bee9168cfa416  
Repository: gexahedron/unit-vector-flows-lean  
Reviewer: /root/paper_gap_audit, 2026-12-09

This is a non-author review of five modules under JainFirst/Unconditional/ContinuationPhysicalPhase/:

| Module | Git blob | Public heads |
|---|---|---:|
| NativeContract | f4ab178900bd8545b79c8ea9f21aa758b45e121f | 1 |
| NativePhaseContinuity | c210a7ce0333bb8c7c32351c2b8651b7004e32ac | 2 |
| NativeParameterPullback | 279c62e055b85cb86b246817a610fb39d84c2b8f | 9 |
| CompactNativeContinuity | ff8e70ab1cee9b44aa9cc9b66d10b7601753b093 | 8 |
| MovingNativeContinuity | 8ac4808939760510926ad936562ed48815e38dbe | 8 |

I also checked the revised NativeProbeContinuity import/proof cleanup and the two compiler API repairs in FiniteProbeContinuity. This does not claim an independent acceptance review of all 32 contribution roots. I did not author the five primary modules or these two updated modules, edit their sources, or run a competing compiler during the review.

The [JSON companion](native-attachment-795a5741.json) records exact Git blobs and SHA-256 values for the reviewed modules, supporting interfaces, dependency configuration and contribution manifest.

**Verdict:** no mathematical blocker was identified. The parameter restriction preserves the supplied family, literal original source gauge, source radius and induced neighborhood. The four signed compact/moving consumers establish continuity in the dual norm of the same original base weighted source. The dependency cleanup preserves the geometric statements.

This remains source-level approval. Full exact compilation, the complete axiom/origin audit, and the final all-nine retained-family attachment remain separate acceptance obligations.

## 1. The native C0 predicate is an exact projection

HasLocalGaugeNativeC0 records one positive source radius $\rho$, one open neighborhood $N$ containing the supplied gauge base, the original MapsTo condition from that closed source ball into each original tube region, and joint continuity of the actual native tube map on $N$ times that same closed ball.

The predicate uses the supplied tube family and supplied ContinuousWeightedSourceGaugeFamily directly. It does not choose a new family, new gauge, new weight, or new value reader.

The original upstream HasLocalGaugeNativeC1 contract was independently inspected at commit 23396bf893065b17bbdf812d7d37f74a6b2259e6 in the earlier [probe review](native-probes-92a334a5.md). Substituting $T_q=(W_q).\mathrm{tube}$ gives exactly these native C0 and region clauses. The extra equation smoothness and uniform C1 clauses may be forgotten without changing $\rho$, $N$, or the actual gauge.

NativeContract defines this projection predicate. It does not itself import the upstream predicate or prove a final upstream-to-paper attachment. That integration boundary remains explicit.

## 2. Parameter pullback preserves the original data

The existing original-source G.pullbackParameters construction was inspected directly. Its neighborhood is the literal preimage of the old gauge neighborhood, its gauge is the old G.gauge at the induced parameter, and all six coefficient fields are composed with the same parameter inclusion.

NativeParameterPullback exposes the induced map between these actual gauge neighborhoods. Its gauge identity is the original pullback identity. The parameter-continuity proof composes with the map
$$
(q,x)\longmapsto (\iota(q),x).
$$
The source state $x$ is unchanged.

For every supplied old radius $\rho$ and old neighborhood $N$, the region and native-continuity lemmas return the same radius and the induced-neighborhood preimage of $N$. The source norm is still the norm of the same original base StripW1p space. No inverse source equivalence or auxiliary norm is inserted into this restriction step.

The existential HasLocalGaugeNativeC0.pullbackParameters wrapper unpacks its input witnesses and returns that radius and that preimage neighborhood. Its statement is existential, while the pointwise lemmas expose preservation of any explicitly supplied $\rho,N$. When a final attachment retains already named witnesses of the stronger C1 contract, those pointwise lemmas allow the same witnesses and their additional C1 clauses to be kept together.

## 3. Raising the neck threshold keeps the actual original gauge

The map neckRayInclusion sends a neck on the later ray to the same real neck value on the original ray. It changes only the proof that this value exceeds the original lower bound.

For each of the four signed consumers, the original-ray theorem takes the given gauge $G$ at the corresponding original-ray basepoint and defines
$$
G'=G.\mathrm{pullbackParameters}(\mathrm{neckRayInclusion}).
$$
It then transfers the native C0 contract through that exact gauge. It does not invoke a new existence theorem to select another gauge.

All occurrences of the frame/tube family remain T.frames at the same real parameter. The differing proofs of the lower-bound inequality do not represent different mathematical frames. The original source planes at the basepoint, weight $\delta$, exponent 4, completed source norm and physical tube region remain the same.

The pulled-back native neighborhood is open in the later-ray gauge neighborhood. This is the appropriate relative topology, including at the later ray's endpoint. An extension below the selected neck threshold is not required.

## 4. Both compact and moving signed comparisons are faithful

The compact and moving comparison theorems each fix the reference tube and actual chart already stored in the supplied phase data. The reference does not change while the current neck varies.

The anchor lies in the retained component window. Its transverse coordinate is in the open interval, and the shifted anchor remains interior. The original width/window bound and the current neck's lower bound place both the reference and current anchors beyond the appropriate splice plateaux. Those are exactly the hypotheses supplied to the original whole-ball tube-comparison lemmas.

The current tube radius equals the original common coefficient radius, as does the reference tube radius. The proof uses their exact equality and the supplied isometric comparison. It does not reduce the original coordinate radius.

The compact consumer uses the supplied clock-independent displacement readout law. The moving consumer uses the supplied full-fibre base-readout naturality law. Those are the actual nonlinear laws used to identify all original fibre points in the ball. Neither consumer replaces them by a derivative-only equality.

The moving direction Bool, full ambient target, original boundary tracks and full Hamiltonian chord inputs remain explicit parameters of the same T. The argument covers each moving direction without choosing a replacement family.

The sign conventions are consistent:

| Breaking sign | Current physical point | Shift used by the source functional |
|---|---|---|
| Negative | $z-R$ | $+R$ |
| Positive | $z+R$ | $-R$ |

These signs agree with the physical-map convention that evaluates at $z-a$ for shift $a$. The same signs occur in both compact and moving consumers.

## 5. The continuity target is the actual dual norm

NativePhaseContinuity restricts the continuity domain to the supplied $N$ while retaining the same source gauge and fixed base source.

The ambient compact-test functional varies in continuous-linear-map norm with the shift and the actual fibre alignment. The original source-gauge reader also varies in continuous-linear-map norm in the fixed ambient raw-jet completion. Composing these maps and using the exact definition of sourceFunctional gives
$$
q\longmapsto
\lambda_q\circ (G.\mathrm{gauge}\ q).\mathrm{sourceEquiv}
$$
as a continuous map into the normed continuous linear maps from the original base StripW1p source to the reals.

Thus the target is the actual dual norm on the fixed base weighted source. The theorem does not merely prove continuity of the scalar value for each separately fixed source state.

The final signed neighborhood wrappers retain the positive source radius, open neighborhood, basepoint membership, original-region clause and joint native-map C0 clause, then append this dual-norm continuity for the same gauge.

## 6. The NativeProbe dependency cleanup preserves the statement

The original augmentedTube is exactly
$$
x\longmapsto (x.1,S.\mathrm{tube}(x)).
$$
The revised hgraph hypothesis displays this lambda directly. It is definitionally the same graph equation. Existing actual chart_graph proofs remain compatible by unfolding that exposed definition.

The new private nativeProbe_stripMap_eq_tube helper proves
$$
\operatorname{stripMap}(S.\mathrm{map}(x))(z)
=
S.\mathrm{tube}(z,S.\mathrm{fullBoundedValue}(x)(z))
$$
for the original assumptions $x\in S.\mathrm{region}$ and $z\in\mathrm{closedStrip}$. Its three-line proof uses the existing public stripMap_eq_tube, fullBoundedValue_apply and closedStripValuePoint_coe equations. No new geometric assumption is introduced.

Mathlib.Geometry.Manifold.LocalDiffeomorph supplies PartialDiffeomorph and the inverse/open-partial-homeomorphism API used by the proof. The heavy PhysicalPullback import and its now-unused namespace opening are removed. Original Graph and RoundGraph source files remain untouched.

A read-only source-graph comparison reduced this native core's project dependency closure from 2,760 modules to 513. This is a dependency estimate, not a substitute for receipt qualification or an executable proof check.

## 7. Compiler observations and remaining acceptance work

The FiniteProbeContinuity changes at this pin are two API repairs: the current sum-application simplifier name, and explicit simplification of the isometry/equivalence coercions. Its statements and hypotheses are unchanged.

I inspected the strict local receipt for its exact source SHA-256:
8539948d788fbb63f660a0d009574ae8bdd3d3ebf9e21586ba94c67aaaf6eb67.

The receipt reports exit code 0, stable inputs, warningAsError=true and all six fresh outputs. Its SHA-256 is:
96ebda26efca3c0fb6c73baf4a4a0faaefc0aebb3bce714f81142bce70a4077b.

That is component-level diagnostic evidence. It does not accept the five attachment modules or the whole contribution.

Final acceptance still requires:

1. Exact fresh checks of the attachment modules and revised native core, followed by all contribution roots and exhaustive public-origin/recursive axiom audits.
2. Formal attachment of the literal C0 projection and retained naturality from the same upstream selected value.
3. Independent review of the final all-nine paper-facing output at its own exact source pin.
4. Evidence pinned to the final integrated revision.

No manuscript change is recommended by this review. The same-gauge restriction and dual-norm conclusion agree with the physical phase-slice contract.
