# Chain-energy audit

**Recommend one direct cut:** retire continuation-homotopies--composition-total-energy and add composition-physical-jets directly to composition-collar. Its energy conclusion follows by extracting arbitrary sequences using the compactification already required there, and identifying the two fixed comparison windows.

**Keep parameter-limit-energy and end-breaking-total-energy Open.** The former has a concrete class-plus-correction proof route below. The latter additionally needs either the corresponding fixed-support correction adapter or capture of its prescribed escaping strip inside the extracted limit. I found no compiled native theorem directly supplying that H-family capture.

Baseline: isolated reconstruct checkout, commit 1d8a17ec916043f8c7684540c8d99a6339b47725, branch codex/native-proof-simplification-round2-20261210. Baseline inventory is 771 = 615 Proved + 146 Open + 10 Conditional. The safe one-row candidate gives 770 = 615 Proved + 145 Open + 10 Conditional. No source, active metadata, renderer, cache, job, commit or push was changed. No consultations, subagents or builds were used. This report and its provenance ledger are the only writes.

## 1. Exact native defect, including classes, caps and signs

Use physical coordinates s increasing from the negative end x− to the positive end x+. In the actual Lean convention, x+ is native input and x− is native output. Let H be the literal ContinuationData.hamiltonian and let R_H(u)=∫∂sH(s,t,u(s,t)) ds dt. ContinuationEnergy and ContinuationEnds give

E(u)=A(u)+B_H(u)−R_H(u),

where B_H(u)=∫₀¹H+(t,x+(t))dt−∫₀¹H−(t,x−(t))dt.

This sign matters: the manuscript's auxiliary perturbation P has the opposite sign from H_native=A.hamiltonian−P. Its positive curvature correction is therefore −R_H. Do not copy the manuscript's κ notation into Lean with the wrong sign.

Set F=PlanarGraphContinuation.primitive σ₀ σ₁, X_u(s)=Re(u(s,0)'s planar coordinate), and let ρ be the actual physical collar clock. Write

Vρ(u)=ρ+F(X+)−ρ−F(X−),
Qρ(u)=∫ρ′(s)F(X_u(s))ds.

The proved NativeContinuationBoundaryCollar.fullArea_eq_endpoint_correction states exactly that the full collar area is Vρ−Qρ. The actual bridge uses strip area PLUS this collar.

Let β_u denote the stabilized late capped class on the genuine fixed Lagrangian pair. The accepted invariant-area bridge and class-identification producers identify χ(β_u) with the limiting strip-plus-collar area. Thus the required whole-strip identity is

**E(u)=χ(β_u)+B_H(u)−Vρ(u)+Qρ(u)−R_H(u).**

Here χ is the original fixedBoundaryArea/pairArea character, not a new character defined from energy. The relevant existing heads are:

- ContinuationStrip.integral_density_eq_area_add_boundary_sub_curvature;
- ContinuationStrip.tendsto_area_rectangles and energy_eq_of_area_limit;
- NativeContinuationBoundaryCollar.fullArea_eq_endpoint_correction;
- fixedBoundaryArea_polygonClass_eq;
- selectedRelativeContinuation_invariantAreaCorrection_of_originalPacketWeight;
- selectedRelativeContinuation_collaredClassIdentification_of_originalPacketWeight.

The last theorem retains the explicit end corrections: the late capped class is actualCollaredClass + actualCollarEndCorrection(1) − actualCollarEndCorrection(0). They must be retained and cancelled by the same full chord paths; they cannot be silently discarded.

For a matched finite chain u₁,…,u_m, define Δ of any quantity as its value on u_n minus the sum of its values on those very levels. The exact limiting energy defect is

**E(u_n)−ΣE(u_j)=χ(β_n−Σβ_j)+ΔB_H−ΔV+ΔQ−ΔR.**

At finite cuts there is additionally −Δεcap, where εcap=negativeSewnArea−positiveSewnArea, because the bridge says χ(βcut)−(stripArea+collarArea)=εcap. These cap errors tend to zero. A diagonal choice of sufficiently late cuts for each source and finitely many levels gives errors <1/n; no uniform cap rate over all source strips is needed. The cuts may change, while the maps, charts, endpoint paths, selected members, weight and relative parameter remain fixed.

Complete chord matching cancels ΔB_H. Matching the same endpoint clock values and complete lower endpoints cancels ΔV and the full end-correction chains. In particular, an autonomous intermediate level can have constant clock 1: its Q and R vanish, but its V term need not. Keep that V term when telescoping.

## 2. What the class input must establish

Parameter-limit-classes is Open and explicitly requires complete class accounting, including all extracted bubbles and the absence of an unrecorded neck class. After the same-family bubble exclusion it gives the relevant class defect zero, provided its promised collar/cap identifications are actually supplied.

Capped-weights--continuation-parameter-class-addition is also Open. It concerns the original coefficient-labelled classes of the actual recovery maps, not a freely chosen literal concatenation. ContinuationStrip.sewClass_eq_add only proves the latter.

There are two legitimate routes from those classes to the area term:

1. Prove the chain identity on the common genuine fixed-pair capped classes, retaining all matching end corrections. Apply χ by additivity.
2. Form the closed fixed-pair defect D, prove boundary(D)=0 using full matched end paths, and identify its original graph degree. ContinuationCollaredAreaDegree.pairArea_eq_two_pi_mul_originalDegree then gives χ(D)=2πΣdegree(D). Only vanishing of that scalar degree defect is needed for energy.

The second route uses the existing movingEvaluation, which is defined as cylindricalPolygonDegrees composed with movingClassMap. The inverse-circulation exponent is its negative. No coefficient specialization is required.

However, one cannot apply an area character directly to a class on the larger coefficient cylinder: that lower label is not the genuine fixed Lagrangian used for invariant area. The collar/relabel diagram and cancellation of endpoint correction chains must be proved. The required same-map coefficient-label attachment remains capped-weights--continuation-moving-track-labels, which is Open. Equality of evaluated unit weights is not a substitute for equality of integer classes or degrees.

This is a finite-chain adapter to existing geometric class/degree theorems, not a new area–index law. It is not already a compiled declaration.

## 3. One fixed-window functional handles both neck regimes

A useful simplification avoids estimating the energy on the long complementary neck directly.

Let η=Real.smoothTransition, g(T)=gate T, α(T)=relativeScale T, and d±(T)=b±+α(T)c*±. Keep c* fixed. The exact published Hamiltonian is

H_T(s,t,p)=A.hamiltonian(t,p)
 −g(T)[P+_{d+(T)}(s+T,t,p)+P−_{d−(T)}(s−T,t,p)].

The clock is ρ_T=η(s+T)−η(s−T) in the forward orientation, and 1−ρ_T in the reverse orientation. Write ε=+1 or −1 respectively and U⁺_T(r,t)=u_T(r−T,t), U⁻_T(r,t)=u_T(r+T,t).

The perturbations and their source derivatives have fixed support inside [0,1]²; η′ has support inside [0,1]. Translation invariance and linearity give the exact correction J=Q−R:

**J_T(u_T)
 = ε∫₀¹η′(r)F(X⁺_T(r))dr
 − ε∫₀¹η′(r)F(X⁻_T(r))dr
 + g(T)Σ±∫[0,1]² ∂rP±_{d±(T)}(r,t,U±_T(r,t))drdt.**

No g′(T) or α′(T) occurs: ∂s is taken at fixed T. Overlap of translated supports at short necks causes no problem, since this is a sum of integrals, not a disjoint-union assertion.

For finite T_n→T₀, local closed-strip convergence gives U±_n→u∞(r∓T₀,t). Joint smoothness of the original perturbations and compact parameter segments give dominated convergence, hence J_n→J_{T₀}(u∞). At T₀=0 the two clock terms cancel and g(0)=0, as required for the literal identity datum.

For T_n→∞, the canonically recentered maps converge on the two fixed windows to the original selected K₁ and K₂ levels. Since g(T_n)=1 eventually and α(T_n)→0, the same fixed-window argument gives J_n→J_K₁(u₁)+J_K₂(u₂). Every autonomous level contributes J=0.

For an end-breaking recovery, T_R→T₀, so J(g_R)→J(w); the escaping autonomous v again contributes J=0. Thus the class identity plus this compact-support continuity proves the desired energy limit without a separate total-neck-mass estimate.

The compactness used for domination is the image of the **fixed selected** parameter segment {b+ac* : a∈[0,1]}, together with the actual compact target window. A bounded ball in the Hilbert space is not compact. Native family joint smoothness, source-support theorems, relativeScale limits and window Hamiltonian jets exist; this particular differentiation/translation/DCT assembly does not.

Collar density itself does not vanish where ρ′=0. For example, with ρ=1 it contains X′(σ₁(X)−σ₀(X)). First use fullArea_eq_endpoint_correction; only Q then localizes to the transition windows.

## 4. Direct compactness cut for composition-total-energy

This route preserves parameter-limit-energy's existing contract on the retained extraction subsequence. It does not broaden that producer to arbitrary recovery families.

Suppose the full composition energy limit failed. Choose a violating sequence T_n→∞. The existing composition-recovered-index action supplies native fixed-state index zero for these same recovered maps, at the same δ. Parameter-compactification, already an input of composition-collar, supplies a retained extracted limit and its energy convergence. Its index-zero classification allows only a composition pair at T=∞.

There is no translation quotient on either continuation component. The classification and equation-passage contracts recenter at the same two canonical windows. Composition-physical-jets identifies the extracted left and right maps literally with the supplied u₁ and u₂ on every compact closed-strip window. Pointwise uniqueness on an exhaustion identifies the full native maps. The common full chord is then the same parametrized path, not merely the same intersection point; endpoint tags and original data are retained.

The extracted energy convergence is therefore E(g_{T_nk})→E(u₁)+E(u₂), contradicting the chosen violation. This is the ordinary “every subsequence has a convergent subsubsequence to the required scalar limit” argument.

This does **not** infer compactification convergence from jets. It first obtains the full extracted convergence, including energy, from parameter-compactification and only then uses jets to identify its components.

Exact ledger:

- Retire continuation-homotopies--composition-total-energy.
- At continuation-homotopies--composition-collar remove that input and add continuation-homotopies--composition-physical-jets.
- Retain composition-recovered-index and parameter-compactification, both already inputs.
- No new action ID, no changed selected witnesses, and no new curvature or class producer.
- Counts become 770 = 615 Proved + 145 Open + 10 Conditional.

The graph contains no path from parameter-compactification back to composition-collar or either recovery-energy row. Thus this argument creates no energy cycle. A source-level sequential adapter still needs ordinary verification before implementation.

## 5. End-breaking capture: hold the row for now

The analogous argument identifies the unshifted central component with w. An unbroken index-zero limit is impossible because the identical native operator at w has fixed-state index −1. Classification leaves one autonomous index-one component v′.

The remaining step is identifying the prescribed escaping physical v with v′ up to its allowed autonomous translation. Its centre cannot simply be declared equal to the extracted centre.

A possible proof uses the energy convergence of the extracted chain, positivity of v's energy and finite-window integral convergence: if the prescribed and extracted centres diverged, disjoint windows around w, v and v′ would have more limiting energy than E(w)+E(v′). If the centre difference is bounded, pass to its limit and identify the translated maps. This uses the already extracted energy convergence, not the desired recovered energy limit. It is a plausible small capture adapter, but I found no directly applicable compiled H-family theorem proving it.

The available prescribed_broken_centres_captured_by_exhaustiveProfiles is for an autonomous Strip A source and takes StripBrokenConverges, whose public contract already includes convergence to the prescribed pair's total energy. Its proof internally discards that final clause, but still uses autonomous zero-Hamiltonian source and residual-window machinery. Reusing the public theorem here would either be circular or require a new varying-H source attachment.

Therefore do not retire end-breaking-total-energy yet. Pay either this capture adapter or the class/degree plus fixed-window correction adapter above. Keep the same v, its physical phase, w, τ_R, full chords and c*.

## Adapter and cycle ledger

| Adapter | Available source | Remaining exact attachment |
|---|---|---|
| Native energy identity | ContinuationEnergy; ContinuationEnds | Combine the actual cap/collar bridge with the same exhausting cuts. |
| Invariant physical area | NativeContinuationEndpointInvariantAreaApplication | Retain late capped classes and signed cap errors; no uniform cap rate is assumed. |
| Chain area/degree defect | ContinuationCollaredAreaDegree.Core; movingEvaluation | Match finite-chain full ends and prove the same collar/relabel/end-correction diagram. |
| Relative Hamiltonian differentiation | MovingData.data_hamiltonian; MovingRelative.translatedData | Derive the exact ∂s formula and fixed translated support for that derivative. |
| Compact correction continuity | Original jointSmooth_perturbation, source support, parameter segments | Fixed-window integral continuity/DCT for the same maps and parameters. |
| Composition recovery energy | Parameter-compactification, recovered index, physical jets | Sequential extraction and literal identification in canonical windows; no new analytic estimate. |
| End-breaking recovery energy | Same extraction plus physical jets | Prescribed escaping-centre capture, or the direct class/correction adapter; unpaid. |

Neither parameter-limit-classes nor continuation-parameter-class-addition has any of the three target energy rows in its current prerequisite closure. Their closures do contain a priori energy bounds and small-energy results; those are not energy conservation and are legitimate upstream input.

There is nevertheless a source-level trap: NativeCylindricalSelectedBrokenWeightsCore's existing eventual class theorem takes StripBrokenConverges, including energy convergence. It cannot establish the homotopy class-conservation action by treating that predicate as class-free. The actual parameter class proof must derive complete neck/bubble accounting independently of the energy conclusion being sought.

All statements above retain every proper stage including the empty stage, the same original full chords, maps, K₁/K₂, selected relative parameter c*, collar clocks, packet δ and coefficient characters. No compactification, native DCT wrapper, new class identity or executable acceptance is claimed by this audit.
