# Independent review: native C0 probe continuity

## Pin, scope and verdict

This non-author source review covers three exact files at commit `92a334a5de07275e89b2d83b3c8b9d423164ae67` in `gexahedron/unit-vector-flows-lean`:

| File | Git blob |
|---|---|
| SourceProbes.lean | e72a615fd40fc4f7c2f8749aaf6fdae4497bf2d8 |
| FiniteProbeContinuity.lean | 15eb6206566cc4f6012eb9221f6c78ba44b44e6f |
| NativeProbeContinuity.lean | 28e04ae44b9eb6ebcdd8b79c413751140b67868d |

These files are under JainFirst/Unconditional/ContinuationPhysicalPhase/. The review covers eleven public theorem heads and the private finite-basis reconstruction helper. The [JSON companion](native-probes-92a334a5.json) records exact source and supporting-interface hashes.

Reviewer: /root/paper_gap_audit, 2026-12-09. I did not author these three modules. I authored separate analytic core modules in the same contribution; this is not a non-author review of those separate modules.

**Verdict:** no mathematical blocker was identified. Under the written hypotheses, the whole-neighborhood conclusion follows from the literal original native map, the same source gauge, the same positive source ball, and one fixed full-radius reference chart with exact nonlinear comparison. The proof does not require the discarded retained-feature continuity field.

This is source-level approval of the argument and interface match. Exact compiler acceptance, the final retained-family attachment and the complete contribution audit remain pending. This review does not authorize closing the blueprint action.

## 1. The source probes are actual original source states

The interior source-probe theorem uses the existing compact interior bump theorem at the chosen point. The bump is smooth on the closed strip, compactly supported, and zero on both boundary edges. It therefore satisfies the supplied original trace planes, regardless of those planes. The existing compact-jet membership theorem places its actual weighted jet in StripW1p δ planes 4.

Its point value is recovered through the supplied tube's fullBoundedValue_smooth theorem, using the required almost-everywhere equality of that same weighted jet. The reader is the tube's actual unweighted physical value reader.

For a finite family of prescribed values, the small-probe theorem first chooses actual source witnesses $x_j$, then uses
$$
c=1+\sum_j\|x_j\|,\qquad \varepsilon=\rho/c>0.
$$
Every scaled witness has norm at most the supplied $\rho$, and linearity gives its exact scaled prescribed value. The construction also works for an empty index type. It does not need a uniform bound on a parameter family.

The transported-probe theorem handles an arbitrary supplied genuine source equivalence $g$. It first obtains current-source probes within radius
$$
r=\rho/(1+\|g^{-1}\|),
$$
then pulls them back using $g^{-1}$. The final witnesses lie in the exact original base-source closed ball of radius $\rho$, and evaluation after $g$ returns the prescribed scaled values. The intermediate $r$ is used only to construct witnesses. The conclusion retains the original ball and supplied equivalence.

## 2. Finite probes establish operator-norm continuity

The moving-isometry estimate is correct:
$$
\operatorname{dist}(e_qv_0,e_0v_0)
\leq \operatorname{dist}(v_q,v_0)
+\operatorname{dist}(e_qv_q,e_0v_0).
$$
Its first term uses only the exact isometry property. Thus convergence of moving probe vectors and their moving images implies convergence on the fixed base vector. Operator continuity of $e_q$ is not an assumption.

The finite-basis identity reconstructs a continuous linear map as the finite sum of its basis images multiplied by the coordinate readers. Each rank-one reader varies continuously in operator norm. Convergence on the finite basis therefore gives convergence in the operator-norm topology.

The positive common probe scale can be cancelled because it is nonzero. Its value may depend on the basepoint where continuity is being proved.

The whole-$N$ theorem has the correct quantifier order: it enters the continuity argument at one $q_0\in N$, chooses its finite probe states there, and holds those states fixed as $q$ varies near $q_0$. It does not require a continuously chosen family of probe states across basepoints. Its conclusion is ContinuousOn on $N$, with the relative topology; openness of $N$ is unnecessary for that conclusion.

## 3. Continuity of the actual gauge reader is justified

The gauged source-probe theorem uses the same supplied ContinuousWeightedSourceGaugeFamily throughout. Its exact pointwise identity is
$$
(T_q.\mathrm{fullBoundedValue})(g_qx)(z_q)
=
g_q.\mathrm{forward}(z_q)
\big((T_a.\mathrm{fullBoundedValue})(x)(z_q)\big).
$$

The imported native_fullBoundedValue_sourceGauge establishes this on the entire closed strip. Its proof identifies the actual raw jets almost everywhere, then extends equality using the genuine continuous representatives, including the edges. Evaluation at the selected point is therefore justified by a pointwise identity.

The supplied gauge family's forward field is norm-continuous in its bounded continuous function space. Joint evaluation at the continuously moving point is continuous. The fixed tube reader at the base is a bounded continuous function, so evaluating it at that same moving point is continuous as well.

The imported reader identity requires completeness of the model space. NativeProbeContinuity assumes finite-dimensionality over the reals, which supplies that completeness. The compact source-probe construction itself does not introduce an unnecessary completeness or finite-dimensionality hypothesis.

## 4. The fixed chart and original regions are retained

There are distinct radii in this argument:

| Quantity | Role |
|---|---|
| $\rho>0$ | The common closed ball in the original weighted base source from the native continuity contract |
| $(T_q).\mathrm{radius}$ | The original open fibre ball controlling the actual tube's coordinate region |
| $S.\mathrm{radius}$ | The radius of the fixed reference tube, equal to each relevant current tube radius |

The original hregion maps every state in the supplied closed source ball into the actual tube region. The actual value_ball theorem puts its point value in the original open fibre ball. The weighted source norm and model-fibre norm have separate roles.

The reference chart is fixed before $q$ varies. Its source is exactly
$$
\mathrm{openStrip}\times B_E(0,S.\mathrm{radius}),
$$
and its graph is exactly the supplied reference tube's augmented map. The isometry and exact radius equality put each aligned value in this same chart source.

The nonlinear comparison hypothesis is required on the whole original fibre ball:
$$
S.\mathrm{tube}(z_0,e_qv)=T_q.\mathrm{tube}(z_q,v).
$$
A derivative identity at zero would be insufficient. The current statement exposes the required full nonlinear identity explicitly.

For $q\in N$ and a state $x$ in the supplied original closed source ball, the proof obtains
$$
e_q\xi_q(x)
=
\operatorname{pr}_E C^{-1}
\left(z_0,\operatorname{stripMap}(T_q.\mathrm{map}(g_qx))(z_q)\right).
$$
Here $\xi_q(x)$ is precisely the original full-value reader after the original source gauge.

The image lies in the fixed chart target because it equals the chart image of $(z_0,e_q\xi_q(x))$, a point in the exact chart source. Continuity of that one inverse chart therefore applies. No additional target-neighborhood containment is presumed.

The native compactified map has target C(Square, M). The moving strip point is sent continuously to the compactified square. Joint continuous evaluation gives continuity of the actual physical point entering the fixed inverse chart.

## 5. The whole-neighborhood conclusion uses the same gauge

The basepoint theorem properly uses the identity of the source gauge at its own base parameter $a$.

The stronger whole-$N$ theorem does not reuse that identity at an arbitrary $q\in N$. It invokes the transported-probe construction using the actual equivalence
$$
(G.\mathrm{gauge}\ q).\mathrm{sourceEquiv}\ \delta\ h\delta\ 4.
$$
This produces base-source states in the same supplied closed ball with prescribed current-source values at $q$.

The unaligned reader for each such fixed state is continuous by the original gauge-reader identity. Its aligned reader is continuous by the same native-map contract and fixed inverse chart. The finite-probe theorem gives operator-norm continuity of the supplied actual alignment at every $q\in N$.

No global bound on the inverse gauges is needed. The witness construction uses the finite operator norm of the one inverse equivalence at the point where continuity is being proved.

## 6. Match to the original native C1 contract

I inspected the upstream declaration at the separate, immutable PR 134 source pin
`23396bf893065b17bbdf812d7d37f74a6b2259e6`, on branch
codex/continuation-equation-continuity-20261209-830f.

In ContinuationEquationContinuity/EquationNativeContinuity.lean, gaugeNativeMap is literally the original tube.map applied to the original sourceEquiv of the state. Its target is the original compactified native map space C(Square, M).

HasLocalGaugeNativeC1 supplies one positive $\rho$, one open $N$ containing the gauge base, the exact original-region MapsTo condition, its additional equation smoothness/C1 conclusions, and joint native-map continuity on
$$
N\times\overline B_{\mathrm{StripW1p}}(0,\rho).
$$
Substituting $T_q=(W_q).\mathrm{tube}$ gives the exact hregion and hnative hypotheses used in the reviewed modules. Forgetting the additional C1 conclusions changes neither the witnesses nor the source ball.

The upstream RetainedCompactIsContinuous and RetainedMovingIsContinuous predicates retain the full-fibre readout law before the “for every base, there exists a source gauge” quantifiers, for the exact families stored in the supplied retained value. This route can consume their native C0 clause without asking for a feature-continuity field that was not retained.

This is an inspected source-interface match. That upstream pin is not treated as merged or compiler-accepted by this review. A formal restriction/attachment bridge must still preserve the literal original family and gauge when passing to the later-neck parameter ray.

## 7. Remaining hypotheses and acceptance limits

The argument uses more than an isolated abstract C0 assertion. It retains the stated original geometric data: the source gauge, nonnegative original weight, finite-dimensional model, continuously moving point, closed-strip membership, interior membership where probes are constructed, fixed full-radius chart, exact equal radius, and nonlinear whole-ball comparison. These are explicit hypotheses, and the final signed compact/moving consumers must discharge them from the same selected family.

Static inspection found no definite mismatch in the imported compact-jet membership, value-reader, gauge-reader or chart identity interfaces. Some steps rely on Lean's definitional identifications of the closed-strip value reader and its bounded extension, or on joint continuous-evaluation instances. Their exact elaboration remains a compiler obligation. I did not launch a competing compiler during this review.

Final acceptance still requires:

1. Fresh checks of these exact modules and their consumers, with the exhaustive public-origin and recursive axiom audit.
2. The exact local-C0 extraction and parameter restriction bridge, preserving $\rho$, $N$, the actual source gauge and the selected tube family.
3. Attachment of the full-fibre comparison law and native C0 certificate to every required original retained compact/moving case, followed by the same-gauge dual-functional conclusion.
4. Evidence pinned to the final integrated source revision.

No manuscript change is recommended by this review. The finite-probe route is a valid proof of the required alignment continuity from the original native-map contract and its explicit geometry.
