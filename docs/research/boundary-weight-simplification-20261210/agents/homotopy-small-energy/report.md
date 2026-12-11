# Uniform homotopy small energy: source-only audit

**Verdict: KEEP OPEN. No zero-adapter cut is justified; net Open change: 0.** The coefficient family is much better controlled than an arbitrary unbounded Hilbert family, but the currently checked small-energy APIs do not yet accept the actual moving-boundary continuation strips. The remaining work is the existing action's uniform local analytic adapter, not an additional proposed graph action.

Provenance: reviewer `/root/build_basis`; immutable baseline `58abe02da7f225570adffc57046f083269e20a33`, branch `codex/boundary-weight-simplification-20261210`; scope `continuation-homotopies--parameter-small-energy`. This is a local source and theorem-contract reading. No Lean/compiler/build, model/subagent consultation, cache copy/provisioning, download or job was used. Only this review directory was written. `source-bindings.json` preserves the original node, all three parents, its direct consumers and exact baseline source bytes. Source hashes are provenance, not mathematical acceptance.

## Exact obligation and retained witnesses

The original statement asks for one threshold hbar > 0 and C >= 0, after the same c* is fixed, for every T >= 0, every native H(T,c*) solution between both complete selected chords of A, every point of the **closed** strip and every 0 < r <= 1/4:

`m = r^2 + integral_(B_r(z) intersect closedStrip) continuationDensity H(T,c*) v`,

`m < hbar  =>  r^2 * norm(D(embedding composed v)(z))^2 <= C*m`.

This includes both strip edges and T = 0. No selected parameter, graph profile, compact-factor map, stage, chord, weight, delta or multiplicity may be replaced. The argument must apply for every proper stage including the empty/base stage, with its original retained datum and tracks. A finite collection of stages permits taking finite minima/maxima **after** valid estimates for the actual stages exist; finiteness does not construct the missing local estimate. Uniformity over unbounded c is not asked for. The explicit `r^2` in m must remain.

## What the actual translated coefficients already give

`NativeRelativeContinuationMovingRelative.shiftedParameter` is exactly `b + relativeScale(T) * c`, and `translatedData` uses those two shifted parameters in the original comparison families (lines 58 and 89). `relativeScale` is `smoothTransition(T) * exp(-T)`; it lies in [0,1] for T >= 0 and equals exp(-T) for T >= 1 (`NativeRelativeContinuationScale`, lines 25–55). Consequently, for one **fixed** pair c*, both parameters lie in the compact continuous image of [0,1] under

`alpha -> (bplus + alpha*c*.1, bminus + alpha*c*.2)`.

This is compactness of one scalar segment, not of a Hilbert ball. The source does not need the latter.

The exact Hamiltonian readback is

`A.H(t,x) - gate(T)*(Kplus.perturbation(bplus+alpha*c*.1)((s+T,t),x) + Kminus.perturbation(bminus+alpha*c*.2)((s-T,t),x))`.

Here gate = 1 for T >= 1, the perturbation windows are the original translated supports, and the tails and middle are literally A (`MovingData.data_hamiltonian`, `.data_hamiltonian_left/right`; `MovingRelative.translatedData_exact_tails/middle`). For T in [0,1], neck values and the overlapping support region are compact. For large T, recentering each fixed-width window removes the unbounded translation; outside those windows the datum is A. Compact target-coordinate sets and the fixed scalar segment therefore provide a plausible finite compact-family source/target jet argument. No derivative with respect to the unbounded neck parameter is required merely to bound the local PDE's source/target coefficients.

This readback is backed by joint Hamiltonian smoothness and `MovingJets.translatedData_left_uniform_jets` / `translatedData_right_uniform_jets` (lines 72 and 107): all raw Hamiltonian derivatives converge uniformly on compact coordinate sets after recentering at the two broken faces. The complex structure is **exactly the same retained A** everywhere, not merely asymptotic (`MovingRelative.translatedData_sameComplexStructure`, line 108; `MovingRelativeGeometry.translatedData_selected_structure`, line 114).

The moving graph is also explicit: `clock(T,s) = smoothTransition(s+T) - smoothTransition(s-T)`, lies in [0,1], and feeds the same affine interpolation of the original outgoing/incoming profiles. `MovingTracks.profile_jointSmooth`, `.profile_bound` and `.profile_eq_shear` retain the actual graph; `.lowerSlice_isProperMap` and `.lowerSlice_isLagrangian` give the exact proper Lagrangian slice. They do not supply a uniform atlas of its moving boundary straightening maps and inverses.

## Exact mismatch with the checked small-energy inputs

1. `StripSmallEnergy.exists_smallEnergy_strip` (line 442) is for an ordinary `Floer.Strip` of one `StripData`, with Hamiltonian independent of s and two fixed compact embedded Lagrangian boundary manifolds. Applying it separately for each T gives `forall T, exists hbar_T C_T`; it does not yield the required single constants. `exists_uniform_smallEnergy_strip` (line 338) instead takes a convergent `OnePoint Nat` family **and supplied** lower/upper `HalfChartDataConvergeWithin`. Actual H(T,c*) is `ContinuationData`, and its `ContinuationStrip` has a genuinely moving lower boundary (`ContinuationCore`, lines 29–89). The checked inclusion `Strip.toContinuation` goes in the ordinary-to-continuation direction; it cannot erase this dependence.

2. The more general `BoundaryOneSided.exists_uniform_smallEnergy_boundary_oneSided` (line 46) does admit source-dependent Hamiltonian one-forms. It still assumes `[CompactSpace M]`, a fixed compact boundary manifold N, one fixed embedding `i : N -> M`, edge structure exactly J0, and `Ks = 0` at the edge for **every** target point. The actual lower slice varies with s. Straightening it by the displayed shear changes the coefficients, potentially introducing an s-direction connection term. Neither fixed A nor pointwise proper/Lagrangian slices prove the theorem's edge-J0/Ks conditions after that change. Those conditions must be verified, or a suitable moving-boundary/local theorem must be proved; they cannot be silently assumed.

3. `HalfChartDataConvergeWithin` (`HalfChartReflect`, line 193) requires, in every target chart, C2 almost-complex coefficients, C3 **Hamiltonian vector fields**, and compact-uniform convergence of all derivatives through those orders **within the half-window**, including the edge. Raw Hamiltonian jets alone are not this proposition: differentiating the Hamiltonian to its vector field costs one derivative and requires the symplectic-chart readback. The existing `EquationHamiltonianConvergence.contDiffOn_hamiltonianVectorFieldInChartAt_of_chart` (line 190) and its convergence lemmas are useful primitives; they have not been instantiated for this entire translated, boundary-straightened family. `ScalarHalfChartConvergence.halfChartDataConvergeWithin_scalar` handles a fixed J and scalar multiples of fixed Ks/Kt; it does not itself handle the affine sum with moving source translations and moving lower boundary. A focused search found no `HalfChartDataConvergeWithin` producer in the actual native continuation modules read here.

4. Confinement is useful for localization, not a `CompactSpace` instance on the original noncompact ambient. In particular, `MovingRelativeGeometry.translatedData_uniform_confinement` (line 146) explicitly confines the **planar projection** to the original rectangle. Even with any additional accepted compact-factor/cylindrical readbacks, a compact image does not make the entire target or proper boundary manifold compact. The existing compact-target theorem needs a local-on-confined-sets version or a proved extension/localization construction with controlled maps and unchanged equation/energy. Restricting to an arbitrary compact intersection is not automatically a compact boundaryless Lagrangian embedding of the required type.

## Energy direction and the zero-energy test

`ContinuationCore.continuationDensity` is exactly `omega(partial_s v, partial_t v - X_H)` and the native PDE is `partial_s v + J(partial_t v - X_H) = 0`. A stationary nonconstant Hamiltonian chord can satisfy `partial_s v = 0`, `partial_t v = X_H != 0` and have energy zero. Thus `norm(dv) <= C*sqrt(E)` is false for this target and must not be used. The required `r^2 + E` estimate allows a uniform bounded forcing term X_H.

The cited `HamiltonianImageContinuationConcentration.exists_continuationDensity_le_embeddedGradient_on_compact` (line 39) has the direction

`continuationDensity <= C * (a * (a+B))`, where `a = norm(D(embedding composed v))`.

It assumes a globally compact M and a compact **source** window. It does not bound the full derivative by small continuation energy, does not give a T-uniform B, and cannot turn the desired small-native-energy hypothesis into small embedded Dirichlet energy. The reverse PDE/taming estimate, with the bounded Hamiltonian forcing and the harmless area term, must be derived if that route is used. Alternatively the correctly matched inhomogeneous boundary theorem could consume the exact native density directly. Either route must preserve the density under coordinate/straightening readback, not replace it by an unrelated ordinary-strip energy.

## Precise remaining lemma and ledger

A sufficient named remaining adapter is `translatedData_fixedParameter_uniform_boundary_chart_package`: after the original c* and retained stage data are fixed, provide a finite local atlas covering the actual confined maps and both actual boundary tracks, with uniformly controlled boundary flattenings and inverse derivatives, uniform taming and the C2/C3 vector-field chart hypotheses (plus the actual edge conditions required by the chosen small-energy theorem), for every recentered local window and every T >= 0. It must include the exact native PDE, embedding-derivative and continuation-density readbacks, and extend to T = 0 and both complete endpoint/boundary maps. This is a specification of missing work, **not an existing Lean declaration or an extra assumed theorem**.

The compact segment and exact window formulas make that adapter a concrete bounded analytic implementation target. They do not pay for it. No available theorem instantiation inspected here eliminates the node while retaining its full original scope. Keep `continuation-homotopies--parameter-small-energy` Open; retain its two consumers (`parameter-equation-passage` and `parameter-bubble-extraction`) and their own varying-data, concentration/index and geometric obligations. No ledger reduction, graph change or Formalized promotion is recommended by this audit.
