# PR314 bubble-extraction compatibility referee

**Verdict: ESTABLISHED for the complete original required moving-H extraction action.** The proof is a direct mathematical application of already accepted generic concentration, rescaling, area and removal results to the actual selected smooth graph families. I found no extra independent analytic adapter. This is not a claim that a specialized varying-H Lean wrapper has compiled.

Reviewed read-only on 11 December 2026 at main `0c258c123bd967353161a9765d81e59d5897c792`, against previous main `52a746cbe2a533a1d96a929e53d2f4c67a8ec024` and the original `5540b7a7` contract. Our PR313 head is `3326f87a90d038e909c6ad5cd47c7e1cd615213c`. No canonical edits, builds, Lake commands or paid/external model consultations were used. The pinned external source was read locally, without modifying its package checkout.

## Original contract and scope

PR314 removes exactly `continuation-homotopies--parameter-bubble-extraction`. Its status, title, statement, assumptions and needs are identical to the record at `5540b7a7`. It concerns arbitrary energy-bounded native sequences of the same selected moving cylindrical `H_{τ,c*}`, fixed complete end chords, any supplied source shifts, all nonnegative finite necks including zero, both infinite comparison windows, the intermediate/exterior autonomous regimes, both directions, and every proper stage including the empty stage.

The requested conclusion is the existence, by actual rescaling at a supplied point of concentration, of a nonconstant physical holomorphic sphere or lower-/upper-boundary disc for the almost complex structure of the original limiting datum at that point. It does not assert a full bubble tree, exact total lost mass, principal-component nonstationarity, complete node matching, relative-class splitting, index loss or bubble exclusion. Those stronger obligations remain at their original surviving suppliers.

As with PR312, this is the original required **moving** triangular-based round trip. It supplies no compact-relative varying-J bounded-middle application. The original long assumptions already fix the moving family and exact autonomous regimes; this is not a new scope restriction. Independent compact endpoint-comparison work remains at `cylindrical-comparison--identify-end-complexes`.

## Threshold, arbitrary sequences and point-picking

The extraction argument requires only the original concentration threshold's positivity. It never shrinks that threshold. The initial `ħ=δ_SE/2` selection from PR312 may be used consistently by every later consumer; no reserve is inferred for an arbitrary already-retained public witness. No solution, point, shift, Z or extracted subsequence triggers a new choice of ħ, c*, weight or comparison member.

Regime classification retains the actual `translatedMovingSmoothFamily` or the appropriate affine family at the actual finite multiplier `relativeScale(τ_n)`, together with the bounded source offset. The coefficient is not set to zero prematurely. Exact tail/middle and track identities handle escaping offsets. These are eventual identities on any fixed bounded local window, not assertions that translated maps solve one global fixed-datum continuation problem.

On that window, compact confinement and the smooth parameter/source/target family give uniform constants C0,B0 such that the original shifted native density satisfies

`0 ≤ e_n ≤ C0*d_n*(d_n+B0)`.

This is the raw form evaluation estimate from `CrossBlock/Compactness/DensityBound.lean:49–86`, with the compact parameter included in the Hamiltonian-vector-field bound exactly as in `RescalingConcentration.lean:41–85`. The constants depend on the fixed compact family and window, not individual solutions. Raw `FamilyReadback.lean:91–127` bounds physical derivative d_n by the actual embedded graph derivative for arbitrary smooth maps and compact-carrier membership. Thus a bound on graph derivative bounds the **original native** density.

The pinned external theorem `TauCeti.exists_strictMono_tendsto_atTop_of_forall_eventually_le_setIntegral_ball` (`EnergyConcentration.lean:248–276`) accepts arbitrary densities and arbitrary controlling functions. It assumes no off-concentration convergence, fixed datum, elliptic estimate, nonnegativity or integrability. Positive mass in every arbitrarily small ball contradicts a uniform derivative-controlled density bound. It returns a strict original subsequence and source points tending to the specified point where the graph derivative diverges. Closed-strip and open-strip masses agree because the two edges are null; restriction to a bounded local window uses smaller balls and nonnegativity. No lower graph/native mass comparison or strict mass margin above ħ is needed.

`StripCompactnessRescaling.lean:35–48` then applies to the actual continuous closed-strip graph derivative and returns Hofer centers c_n, positive ε_n→0 and R_n→∞ with ε_n R_n→0, exact normalization ε_n D_n(c_n)=1 and bound ε_n D_n≤2 on the shrinking original windows. These are refinements of the supplied sequence, centers and scales. This step uses no prior smooth limit away from the concentration point and no bubble-free assumption.

## Fixed graph, both labels and normalized limits

The graph is literally

`w_n(z)=((p_n,0),G_{p_n}^{-1}(z+(b_n,0),v_n(z)))`.

The original smooth gauge and `frozenFamilyLift_holomorphic` make it holomorphic for one fixed target structure. The parameter is real and constant at both source edges; the shift belongs to the graph source coordinate. The two labels are real-parameter-axis × lower/upper source line × the original straightened physical brane. Twice applying the existing product-label construction supplies closed Lagrangian embeddings. The original native embeddings, source identities, compact graph carrier, uniform graph taming and open tame locus satisfy the raw generic hypotheses.

I checked `RescalingCases.lean:80–114` and its proof `:115–151`. It requires only eventual **local** smoothness/equations/traces/confinement on `complexStrip ∩ ball z0 1`, the isometric smooth immersion, closed Lagrangian labels, compact tame carrier and the actual normalized scales. Its conclusion is a literal whole-plane rescaling or one of the two literal signed closed-half-plane rescalings, with all local chart jets. It does not require the Open geometric endpoint-passage conclusion or apply a fixed native-D wrapper to varying H.

In the half-plane branch the normalization point is the whole retained point `b*i`, with b≥0, and the embedded derivative there is exactly one (`HalfPlaneGraphRescalingLimit`, `RescalingCases.lean:54–66`). It is not replaced by zero. The upper affine scale is −ε, a complex-linear rotation/dilation with the same positive square Jacobian, not complex conjugation. `BoundaryNativeReadoutGeometry.lean:27–80` identifies both the original edge and exact original attaching source point.

The auxiliary parameter projection converges to `(p,0)`, and the graph source projection converges to the same constant q0=z0+(b,0). Their derivatives vanish in the limit. Raw `nonconstant_halfPlane_of_normalized_embedded_derivative` (`BoundaryNativeReadoutGeometry.lean:86–96`) handles even a normalization point on the edge; the plane argument is the same constant-derivative contradiction. If the physical forward readout were constant, these two constant projections and injectivity of G_p would make the entire graph constant, contradicting normalization. The bubble is physically nonconstant, not an artifact in an auxiliary direction.

## Graph mass, native mass and finite physical area

Raw `FamilyEnergy.lean:155–204` accepts any chosen graph form, compact parameter/source/physical carriers and an arbitrary raw local solution. It bounds graph density by `CE*(1+original native density)`. It requires the equation only at the point being estimated. The actual source translation has derivative identity, and `frozenFamilyLift_density` gives zero auxiliary area. Tameness makes the local graph density nonnegative. On one fixed bounded open-strip region approaching z0, its integral is therefore bounded by `CE*(area(U0)+B)` using the original total native energy bound B.

Extend the local graph density by zero outside U0. Generic `InteriorMass.lean:24–91` and `BoundaryNativeReadoutMass.lean:26–97` accept arbitrary nonnegative integrable densities and their actual rescaled limits. Actual first-jet convergence and the affine chain rule supply ε_n² times density convergence. Plane preimages eventually enter U0; in half-plane branches this is needed only almost everywhere, exactly as allowed by `rescaled_signed_window_mass_le`. The diameter is null, so no artificial prelimit boundary-density assumption is introduced. Fatou supplies finite limit graph area.

This is **not** prelimit graph/native energy equality and does not compute sharp concentration loss. At the limit both source directions are vertical in the physical fibre. `GaugeFamily.lean:110–129` identifies the vertical gauge derivative, and `NativeFibreArea.lean:59–76` proves the literal planar shear preserves the original native two-form. Hence physical area density equals graph area density **for this vertical limit**. This exact equality, with the vanishing auxiliary/source contributions, gives finite physical area without a non-symplectic projection or Hamiltonian error.

## Frozen equation, actual boundary and compactification

Projecting the fixed graph equation with the constant auxiliary coordinate gives the original gauged graph equation. Raw `BoundaryFrozenGraph.lean:74–111` accepts the actual G_p and D_p, a constant original source q0, and full within-source graph derivatives. It returns physical holomorphicity for exactly `D_p.complexStructure.freezeSmooth q0`. The horizontal Hamiltonian terms disappear because source derivative is zero; the datum is not changed to zero Hamiltonian. `continuation_frozen_tame` (`:36–43`) supplies tameness of that same structure.

The jointly smooth forward readout of the actual rescalings is confined to the original physical compact K, so closedness passes confinement to the limit. The lower label is the original full Lagrangian slice at the exact frozen clock and source point, by `planarGaugeMotion_lower_image`. The literal interpolated profile is an allowed smooth input to the original proper lower-brane Lagrangian embedding. The upper taper is zero, retaining the exact original upper brane. No endpoint point or local linear plane is substituted for the physical boundary condition.

Raw confined removal theorems `SphereRemoval.lean:178–209` and `HalfPlaneDisc.lean:102–118` receive all their hypotheses: original symplectic/nondegenerate closed form, exact frozen tame structure, smooth holomorphicity, finite physical area, compact confinement and actual closed Lagrangian embedding in the disc case. They retain the same plane map or its Cayley readback, including the actual infinity mark. Nonconstancy survives. This does not identify that infinity mark with an unproved principal-component value or supply full bubble-tree attaching/class information.

## Extraction, all-η matching and class duties

The peer's `ordered-levels-residual-review.md` correctly leaves `parameter-ordered-levels` Open. A punctured charged profile may have a stationary principal map and a nonempty concentration set; a bubble's charge is not automatically positive energy of the principal autonomous strip. The moving two-window native realization, ordered centers, uniform charge budget and all-η residual exhaustion remain that original action's duties. The single positive ħ bubble-existence argument does not imply all-η LevelsExhaust or neck energy vanishing.

Our matching/unbroken retirement remains an implication from the exact original ordered extraction and retained full coefficients/tails. Preserve the explicit all-η premise, same extracted subsequence and auxiliary contradiction-subsequence discipline from our review. Bubble extraction does not establish full-class addition or erase caps, necks or marks. `parameter-limit-classes` remains Open with its full original statement accounting for **all** concentration loss; `bubble-negative-index` and the original exclusion work retain their contracts. No cycle or new conclusion is justified by treating this one bubble as a complete tree.

## Integration and source bindings

The peer 52a→0c diff deletes only this one Open action; it changes no surviving status/title/statement/assumptions/conditions and no Lean source. Its five original suppliers remain in every surviving consumer's transitive closure, even where direct edges are minimized. Independent closure checks show zero surviving ancestry deltas, no missing IDs and no cycles. The same check after substituting our sixteen fresh cuts gives **649/609/40 → 633/609/24**; there is no overlap with our retirement set and no double credit.

All 45 donor hashes match the peer bindings and baseline955a. Every donor's bytes match at least one of the already accepted fixed-bubble source `8ba477c69b4a9a16a9911f3aa651f0b89b4c01d8` or small-energy source `0993efcbd2c0ee1918477c676b6c6db4fd7bb5b6`; this is source continuity, not new compiler acceptance. The pinned local external source SHA256 is `b541fe3d95a0a107a9585b9ace7f044a7fcb9caf7314e3a538b9bb81ac3c62e9`, exactly matching dependency revision `aa3cfad1274c06cff25f2b58848498b3c3f68d0f`. Detailed hashes and structural results are in `source-hashes.json` and `structural-check.json`; the exact original action is `original-action.json`.

When reconciling, preserve the peer equation/bubble evidence and the earlier coordinate/phase/topology bindings additively. Replace obsolete prose references to the retired bubble ID by the full extraction-only conclusion when necessary; do not broaden this deduction to full bubble-tree/class accounting or compact-relative homotopies.
