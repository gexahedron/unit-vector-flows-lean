# Independent referee report: TD2 physical disc jets

**Verdict: WITH CORRECTIONS.** The proposed retirement is a valid direct mathematical deduction with **one fewer Open action and zero new mathematical adapter actions**, after the compact source-window correction below is made explicit. The correction is a choice of a larger compact neighborhood on which the already proved local theorems are applied; it does not add an analytic premise. No new native Lean wrapper or compiler receipt is claimed.

I independently read the actual original action in `blueprint/milestones.json`, the candidate, the raw Lean bodies for the original graph ACS, its physical equation, compact tameness and labels, the normalization/trichotomy and normalized contradictions, and the local all-jet readback. The supplied basis is `5540b7a7cd6707adc3952da36af914702e7d9579` in `/Users/n.ulyanov/.codex/worktrees/proof-reduction-20261211-b3c/unit-vector-flows-lean`. I used no author checking code, builds, Git/Lake operations, subagents or external models. Source hashes, exact original records and an independent graph check are saved in this directory.

## The necessary correction: confine the neighborhoods actually used

The draft first chooses K_G from the compact closure of its small bootstrap window V. That alone does **not** supply `hConf` for `C0GradientNormalized`, whose source domain is the full `complexStrip ∩ ball z0 1`. That unit ball can extend outside V. The open-lift proof cannot silently replace this domain by V.

Correct this as follows. Keep V bounded with closure below auxiliary height 3/4. Choose one compact enlarged auxiliary window

    A = complexStrip ∩ closedBall(0,R)

with R large enough that `complexStrip ∩ ball z0 1 ⊆ A` for every z0 in `complexStrip ∩ closure V`. Select K_G to contain all W_m and W_0 values on A, not merely on closure V. For the disc charts the previously established C0 convergence is locally uniform on the **whole auxiliary closed strip**, so `CompactValues.exists_compact_target_of_locallyUniformlyOn` applies to A. It includes every member of the retained tail and the limit.

There is also a direct confinement check in this actual local-S setting: the original trine target is compact, epsilon_m H<1 after a finite prefix, and for |z|≤R the first graph coordinate lies in a fixed physical rectangle about the fixed node, with physical time in [0,1]. The product of that rectangle with the original compact target is a compact K_G. Thus changing physical scales do not make these local graph lifts escape.

For root charts choose the fixed affine chart small enough that this enlarged window avoids the original node. Concretely, at a lower boundary point a distinct from the node, first take V near auxiliary 0 with |Re z|<1/4 and Im z<1/4; its unit neighborhoods have |Re z|<5/4. Choose r>0 with `(5/4)r < |a-node|` and r<1. Then A(z)=a+r z maps those unit neighborhoods to node-free original points. Use the analogous upper chart `a+i-r z`. For an interior point use the chart centered at auxiliary i/2, choose V with closure strictly inside the auxiliary strip, and choose r so the whole auxiliary strip maps into the physical strip interior. The node is on the physical boundary and is therefore avoided. Obtain K_G on the corresponding enlarged compact window before choosing the tame neighborhood.

This correction supplies the literal unit-window hypotheses of the existing normalized contradiction heads. Their shrinking normalized windows eventually lie inside those unit neighborhoods by c_m→z0 and eta_m R_m→0. No new estimate is being assumed.

## Same-C C0 convergence is available before the jet argument

Retain the same originally selected S=F.data aL, P, W, delta, original full face carrier, fixed node, marked disc, original physical scale epsilon and one coherent family C. The existing same-source correction deduction, with the supplied Open normalized inverse and its original bound M, gives

    norm(C_epsilon) <= 2 M norm(F_epsilon(0)).

The accepted original measured centre profile tends to zero at each fixed node. `RetainedJointOriginalDiscWMeasuredValueControl.exists_actual_uniform_measured_value_bound` bounds the original physical supremum reader by B times that **measured** source norm. Thus its values tend uniformly to zero. `CompletedTrineFaceWAmbientBiLipschitzLiteral.exists_actual_trine_uniform_physical_fibre_difference_bound`, applied to the original tube at zero and the same correction values in its eventual fixed fibre ball, bounds the physical displacement from the exact published preglue by L B norm(C_epsilon). The same regional tube-map readback gives this on the full physical closed strip. No equivalence with a scale-independent native source norm is used.

The existing local same-regional-zero regularity and finite-energy results make this very g_epsilon a smooth strip for S, with the original physical equation and both actual original boundary labels. Neither a replacement zero nor a shifted source map is selected here.

The value limits of the actual preglue are the required ones. Its `cutoffCayley` formula tends uniformly to 1 on each compact away from the sole original node; the same marked disc at its attaching point and original Hamiltonian flow give the stationary full chord. For the disc reading, `trineFibrePreglue_rescaled_core` gives exactly the chosen marked Cayley disc after the original reverse flow whenever epsilon |z|≤1/8. This condition is eventually uniform on each compact closed-half-plane K. The physical time tends uniformly to sideTime, so the smooth original flow and its inverse, on the relevant compact data, remove the flow and give the same unflowed representative `fibreDisc a(mark*standardCayley z)`. Its mark and disc are unchanged. Uniform displacement of g_epsilon passes to both readings because it was uniform on the full original strip.

This establishes values only. All derivatives below follow from the actual PDE.

## Exact fixed graph ACS and physical clock

`ContinuationCore.ContinuationData.ofStripData` retains the Hamiltonian and ACS of S, evaluated at the **second physical source coordinate**, and `Strip.toContinuation` retains the literal strip map, equation, endpoints, labels and energy. `PhysicalGraphEquation.continuationPhysicalGraphACS` uses those exact data and their Hamiltonian vector field. In the notation q=(s,t), its displayed algebra is

    J_G(q,x)(a,v)
      = (i a, J_S(t,x)(v-a_t X_S(t,x)) + (i a)_t X_S(t,x)).

The graph equation is proved for `(q,g(q))` in `PhysicalGraphEquation.lean`; its autonomous specialization is also expanded in `EndpointEquation.lean`. It follows from the actual strip residual, not from an unperturbed equation or a coefficient limit.

For the disc reading set, for one fixed H>0,

    A_m(z) = node + epsilon_m H z                 on the lower side,
    A_m(z) = node + i - epsilon_m H z             on the upper side,
    W_m(z) = (A_m(z), g_epsilon_m(A_m(z))).

Both A_m are holomorphic affine maps. A negative real complex derivative in the upper formula is a holomorphic rotation by pi, not a reflection. After a finite original prefix epsilon_m H<1, both map the entire auxiliary unit closed strip into the original closed physical strip and its interior into the original interior. The graph composition therefore satisfies the same fixed J_G equation. Its clock remains `(A_m z).im`; it is never replaced by the auxiliary Im z. Its range lies in [0,1]. The graph s-coordinate is globally unbounded as z ranges over the entire strip, but is bounded on every fixed compact window as established above. A global compact graph target is neither asserted nor needed.

Under secondary Hofer normalization z=c_j+eta_j zeta, the physical first coordinate remains `A_m(c_j+eta_j zeta)`. It is not replaced by zeta or by a normalized graph identity coordinate. Since c_j→z0 and eta_j→0, every fixed secondary compact window remains in the same original compact graph region. This is the point that prevents an escaping-graph-coordinate gap.

The C0 limit is `(node+i*side, d(mark*standardCayley(H z)))`. The auxiliary lower boundary maps to the genuine fixed Lagrangian graph label `horizontalLine(sideTime) × L_side`. The auxiliary upper boundary is artificial and receives no Lagrangian assertion.

## The first-gradient bound is proved, including the boundary

For an original half-plane compact K choose fixed H with H>2(1+max Im K). Then K/H lies below height 1/2. Choose V with compact closure below 3/4 and containing K/H; apply the enlarged-window correction above.

`FixedPhysicalGraphEnergy.physicalGraph_horizontal` gives the standard horizontal complex structure and `physicalGraph_vertical_tame` gives strict original vertical tameness. `CompactGraphTame.exists_tame_open_neighborhood_of_confined_graph` supplies one positive constant Cb and an open neighborhood U of the now correctly confined K_G where `Omega = Cb ds∧dt + omega_M` tames J_G. Its product nondegeneracy and the actual original compact embedded trine brane give the required nondegenerate form and closed Lagrangian graph label via `GraphProductLabels`; `OpenGraphLabels` restricts exactly that label to U, preserving relative closedness. The original product embedding id_R2 × trineSpatialInclusion is an isometry and smooth immersion into a finite-dimensional ambient space.

Suppose the actual embedded derivative norms on a compact Q⊆complexStrip∩V had no uniform bound. Each fixed-map derivative is continuous on Q. `NativeStripC0GradientCompact.nativeC0_compact_uniform_bound_of_no_diverging_diagonal` reduces the desired bound to exclusion of a cofinal bad diagonal with source points tending to z0∈Q. `StripCompactnessRescaling.exists_normalized_strip_scales` applies to those very embedded derivatives: the maps are globally smooth on the auxiliary closed strip, so its global continuity hypothesis is available. It gives centers c_j→z0, positive eta_j→0, R_j→infinity, eta_j R_j→0, center derivative norm 1 and derivative bound 2 on the shrinking original windows.

The source trichotomy is the exact existing `exists_strip_rescaling_trichotomy`. Its upper finite-distance case is impossible because Im z0<3/4: `1-Im(c_j)` has a positive limit while eta_j→0. Equivalently, the existing finite-upper-distance lemma would force Im z0=1. The two remaining cases are discharged separately:

* both sides infinitely far: `C0GradientNormalized.not_normalized_plane_of_locallyUniformly`;
* lower side at finite distance, including distance zero: `not_normalized_halfPlane_of_locallyUniformly`, with `upper=false` and the genuine original side graph label.

The second head requires exactly one boundary trace, not a top trace. It is not legitimate to invoke the two-boundary packaged gradient theorem with an invented artificial boundary; the argument instead uses these two primitive heads as described.

To apply them in U, use the actual local lift and derivative germ argument in `C0GradientOpen`. With K_G chosen on the enlarged unit windows, the lifts are smooth there, retain the actual equation and the one relevant trace, and their ambient derivatives equal the original derivatives in a relative neighborhood of every point in each eventual shrinking window. Consequently the center normalization and bound 2 transfer literally. The primitive proofs produce a normalized plane/half-plane limit of derivative norm 1. Original local uniform values on the shrinking source windows force that same limit to be constant, contradicting norm 1. No gradient, energy or higher-jet convergence is a remaining premise.

The diagonal lemma therefore supplies a bound for the full retained tail on each compact Q. Finite original prefixes are irrelevant to convergence; if needed for an all-index hgrad statement they have their own compact derivative bounds. The choice to apply the theorem to a tail where epsilon H<1 changes no eventual conclusion or selected family.

## Every order and the actual original source domains

`C0SmoothOpen.open_graph_window_smooth_readback_eventually` can now be instantiated with J_G, Omega, U, P=Prod.snd and the actual W_m/W_0. Its first-gradient hypothesis is the conclusion just obtained. Use the actual side graph label as its lower label and, for example, the same legitimate Lagrangian as its unused upper label. Because V has no point of auxiliary height 1, the theorem's upper trace implication is vacuous. It yields all original physical within-chart jets on the full sequence in V.

For the conversion back to the original closed half-plane, no scale epsilon is changed. Put f_m(z)=g_epsilon_m(rescaledPoint(side,node,epsilon_m,z)) and h_m(w)=f_m(Hw). The obtained result is for h_m. Near each point of K/H, the closed unit strip and the closed upper half-plane have identical germs because its height is <1/2. At every z∈K, the original half-plane and the height-H strip also have identical germs. For every fixed derivative order k, the ordinary within-chain rule for the fixed linear isomorphism z↦z/H gives

    D^k f_m(z) = D^k h_m(z/H) composed with (H^-1 id) in all k slots.

The same identity holds for the limit. The multilinear composition has fixed operator bound H^-k, so uniform convergence of the jets on K/H gives uniform convergence on K. This is a fixed source-coordinate calculation, with no derivative of C, varying-operator convergence, extra subsequence or altered physical epsilon.

The root argument is the corresponding local application. At either actual boundary, use the small fixed affine chart and enlarged node-free window specified above; the real auxiliary lower boundary is the actual original side, and upper finite-distance blow-up is excluded. In an interior chart take V with closure inside the auxiliary strip, so both finite-boundary branches are excluded and both trace implications in the smooth readback are vacuous. The graph limit is `(A(z), stationary_full_chord(A(z)))`; no original map is translated or phase shifted. Undo the fixed affine map by the same chain rule. A finite cover of any requested compact node-free root locus gives uniform convergence for every fixed chart and derivative order, including both original physical boundary portions.

The argument works for each positive sequence epsilon_m→0 in the original common range. The usual real-parameter sequential criterion, applied to each fixed compact/chart/order uniform norm, yields the asserted epsilon→0 convergence. It needs no uniformity before all unbounded nodes: the original action fixes the node before taking the limit.

## Exact scope and graph rewrite

This proves precisely the original spatial-jet statement for the same C, W, positive delta, complete original local-S face carrier, fixed node, original epsilon, side sign, full chord and marked representative. It proves neither parameter differentiability nor injectivity nor full-building convergence. The full signed boundary-labelled hclass/classAddition input remains independent: no class equality is inferred from this jet proof or from finite energy.

Replace the sole edge `collar-coverage--disc-physical-jets -> collar-coverage--disc-coverage` by these four original prerequisites, deduplicating repeated IDs only:

1. `face-pregluing--disc-centre-residual`
2. `face-pregluing--disc-equation-continuity`
3. `face-pregluing--disc-slice-inverse`
4. `nonlinear-estimates`

If TD1 is also adopted, make this recursive substitution at target. Archive the whole original jets record, preserving its statement/assumptions and the complete inherited P/W/delta/C/common-range/fixed-node/physical-jet **and separate signed-class** paragraph at the surviving consumer. Explain that its jet part is now discharged by this same-family deduction while the class part remains separately required. Preserve every surviving producer's contract and status. Expose the corrected source-window choices in the mathematical deduction rather than merely citing “standard elliptic regularity”.

Independent graph counting gives 660 active nodes, 608 Formalized and 52 Open at baseline. TD2 alone loses only the jets ancestor, giving 659/608/51. TD1+TD2 loses exactly coverage and jets, giving 658/608/50. Neither substitution introduces an ancestor. There are **zero new mathematical adapters** after the explicit local-window correction. A native assembly wrapper remains implementation work; this report supplies no compiler credit for that wrapper or for any surviving Open inverse, normalization or proper-ray producer.
