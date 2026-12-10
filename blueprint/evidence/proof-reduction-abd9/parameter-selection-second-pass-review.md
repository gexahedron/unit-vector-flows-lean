# Relative homotopy parameter selection from the accepted residual theorem

## Verdict and scope

The full original conclusion of `continuation-analysis--parameter-regularity` follows from its seven existing prerequisites and the accepted generic residual-selection theorems. The open native chart domains, different retained state spaces, actual geometric neck direction, prescribed parameter ball, and identity face fit those theorems without a further native adapter.

This is a mathematical review against commit `ae82658f0ab95d0c5e68f2b638720e9759d4b026`, tree `9443b8414394bed789ce8ee05c210161eba2dfc6`, containing the already reviewed nine-action reduction. No additional graph change or count reduction is claimed by this report. All underlying analytic producers retain their existing statuses.

**Integration condition:** this action owns one global relative parameter. Perform the derived selection once at the original retained-family scope, before all uses of H, and pass that identical parameter to every consumer. Replacing dependency edges alone does not enforce that requirement. A bookmark alias preserves navigation; it is not a proof of witness identity.

## Original contract and all seven retained inputs

The original conclusion is:

> Select one c* in the retained relative family so that H_tau=H_tau,c* has surjective state-plus-homotopy-parameter derivative at every required zero.

The original assumptions fix the graph/data instance, ordered endpoints, full chord paths, boundary tracks, coefficients, retained K families and their selected members. They require one global relative selection for all required fibres, preservation of the identity and already selected K faces, and one c* inside a preassigned positive-radius open ball about zero. The same radius is the closed-ball analytic allowance.

Retain all seven original inputs:

| Original input | Exact contribution |
| --- | --- |
| `continuation-analysis--parameter-data` | The identical relative family H_{τ,c} on every nonnegative neck, with literal identity datum at zero and the same selected comparisons at infinite neck. Every candidate is already relative to these faces. |
| `continuation-analysis--parameter-sections` | Joint smoothness of the full native residual in the original state, actual geometric neck and relative parameter. Its assumptions retain the actual tracks, same frame and completion, and local native zero correspondence, including relative boundary charts. |
| `continuation-analysis--parameter-fredholm` | Fredholmness of the state-plus-geometric-neck derivative at fixed c on the retained original completion, with its identical actual continuation state block and moving boundary variation. |
| `continuation-analysis--universal-onto` | The original prerequisite supporting the actual relative universal-surjectivity producer. Its fixed-K conclusion alone is not substituted for round-trip universal surjectivity. |
| `continuation-analysis--parameter-universal-onto` | Surjectivity of the joint state–τ–c derivative at every positive-neck native zero of the same H_{τ,c}, onto the same weight-δ target. It asserts no surjectivity at τ = 0 or infinity. |
| `continuation-analysis--parameter-chart-cover` | A countable cover of all required positive-neck native zeros, over the required stages and complete chord pairs, by the joint native charts on open subsets of X_j × Λ_c. X_j is the separable retained state space times the actual geometric parameter line. The charts preserve the literal native map, τ and c. |
| `continuation-analysis--identity-face-regularity` | Surjectivity of the actual state derivative at every identity-face native solution, in the same joint section and at the same original weight. The actual operator and weight comparison remains in this existing producer. |

The generic selection proves none of these analytic inputs. It uses their unchanged conclusions, and the original seven prerequisites are preserved even when some are also transitively implied by others.

## Exact theorem and native instantiation

The accepted theorem in `JainFirst/ParametricTransversality.lean` has the following signature, with real Banach spaces X, P and Y:

```lean
JainFirst.residual_isRegularParameterOn_of_fredholm
    [SecondCountableTopology (X × P)]
    {f : X × P → Y} {U : Set (X × P)} {c : Y} {k : ℕ∞ω}
    (hcont : ∀ z ∈ U, f z = c → ContDiffAt ℝ k f z)
    (hFred : ∀ z ∈ U, f z = c →
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X P)).IsFredholm)
    (htotal : ∀ z ∈ U, f z = c → Surjective (fderiv ℝ f z))
    (hk : ∀ z ∈ U, f z = c →
      (((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X P)).index.toNat + 1 : ℕ) ≤ k) :
    ∀ᶠ p in residual P, IsRegularParameterOn f U c p
```

Apply it separately to each chart j from the existing joint native cover:

- X is X_j, its retained weighted state completion times ℝ_τ.
- P is the actual `HilbertParameters × HilbertParameters` relative parameter space.
- Y is its retained original weighted target.
- f is the original joint section in those coordinates.
- U is its original open chart domain, restricted to τ > 0.
- The target level `c : Y` in the generic signature is zero. This generic bound-variable name is unrelated to the relative parameter c.
- The smoothness order is C^∞.

`NativeRelativeContinuationMoving.translatedData` literally takes `(T : ℝ) (c : Λ × Λ)`. Thus P is the original parameter space, not a finite-dimensional replacement or a different parameter for each chart.

The theorem's partial derivative is the derivative in X_j at fixed relative parameter: exactly the original state-plus-τ block supplied by `parameter-fredholm`. Its full derivative is exactly the one supplied by `parameter-universal-onto`. No block identity is inferred from the fixed-K universal theorem, and the geometric neck is not treated as a strip translation.

The retained state and target completions are the original Banach spaces of the section. State separability is an explicit part of `parameter-chart-cover`. The actual Hilbert parameter has an accepted separability and second-countability proof, and finite products retain these properties. Consequently X_j × P is second countable. C^∞ smoothness meets the differentiability-order inequality for every finite Fredholm index at every zero; no global uniform index bound or extra Maslov-index attachment is required for selection.

## Open domains do not require a new global section

The residual theorem takes an arbitrary set U and demands its analytic hypotheses only at solutions in U. It does not require U to be a product. This handles the existing joint chart domains even when state, geometric neck and relative parameter restrictions are coupled.

A local section can be represented by a total function with arbitrary values outside its open domain. No smooth cutoff or extension estimate is required, since the demanded smoothness and derivatives are local at points of U. The exact pinned TauCeti theorem records this invariance:

```lean
IsOpen.isRegularParameterOn_congr
    {f g : E × Λ → F} {U : Set (E × Λ)}
    (hU : IsOpen U) {c : F} {l : Λ} (hEq : EqOn f g U) :
    IsRegularParameterOn f U c l ↔ IsRegularParameterOn g U c l
```

Its proof uses neighbourhood equality to identify the actual derivatives. The same local equality preserves the supplied smoothness and derivative hypotheses at relevant zeros. This representation step changes no native section, physical equation, boundary track, frame, completion or selected family. If the original coordinate equation is already represented as a total function, even this representation step is unnecessary.

## One common parameter in the prescribed ball

For each chart j let R_j(p) be its `IsRegularParameterOn` predicate. The original `parameter-chart-cover` supplies a countable index set J covering the whole required joint zero set, before c* is chosen. The correspondence preserves the relative parameter literally.

Use the accepted theorem:

```lean
JainFirst.dense_residual_forall
    {ι : Type*} [Countable ι] {regular : ι → P → Prop}
    (h : ∀ j, ∀ᶠ p in residual P, regular j p) :
    (∀ᶠ p in residual P, ∀ j, regular j p) ∧
      Dense {p | ∀ j, regular j p}
```

The predicates may describe equations with different state spaces, targets, levels and indices. All share the same P; there is no need to combine the X_j into one Banach space. This gives one dense simultaneous good set R = {p | ∀ j, R_j(p)}.

For the already prescribed radius r > 0, the open ball ball(0,r) is nonempty. Density supplies a member of R in that ball. Choose that member once as c*. Its norm is strictly below r and hence at most r, so the original closed-ball analytic allowance holds with the identical radius. The Baire argument takes place in the complete ambient Hilbert parameter space, not in an open ball regarded as a new Banach space.

Every required positive-neck native zero belongs to one supplied chart. Since that chart preserves the literal c, its parameter is c*, and R_j(c*) gives surjectivity of its original state-plus-τ derivative. No fresh parameter is chosen for that zero, chart, stage, or consumer.

The common choice is for the fixed original graph/data instance and its entire required family of stages and chord pairs. This does not require an uncountable intersection over unrelated graph instances.

## Identity and broken faces

At τ = 0, use the separately retained `identity-face-regularity` for the identical joint section and original weight. Surjectivity of its state block implies surjectivity of its state-plus-geometric-parameter derivative: every target vector already has a preimage with zero geometric component. This does not apply positive-neck universal surjectivity at a face where the relative perturbation directions vanish.

The relative boundary chart and native identification remain in `parameter-sections`. The comparison with the original autonomous identity operator at the same weight remains in `identity-face-regularity`. Neither is inferred from the generic theorem.

At infinite neck, `parameter-data` already keeps the limiting comparisons equal to the two original selected K members for every relative parameter. There is no additional finite comparison face or K selection to construct.

## Integration requirements and current consumers

A valid retirement must preserve one construction at the original family scope: fix the candidate family and all its original analytic producers; form the simultaneous good set from the existing chart cover; intersect with the prescribed ball; bind one c*; then use H_τ = H_{τ,c*} everywhere downstream.

The old assumptions referring to “the one relative parameter c* of parameter-regularity” must continue to identify that one derived selection. They cannot be read as authorizing independent applications of existence at each consumer. The original node and its full witness scope should remain in preserved history, with this derived global choice explained in evidence. A bookmark alias to the seven original inputs is useful navigation but is not the mathematical common-choice guarantee.

There is currently no `witnesses` field value or `conditionalOn` producer pointer targeting `continuation-analysis--parameter-regularity`. Its own witness fields retain the original continuation data, weight, section, selected K member, homotopy candidate data and homotopy section. Its six current direct consumers are:

- `continuation-homotopies--parameter-fixed-index-energy`;
- `continuation-homotopies--end-breaking-preglue`;
- `continuation-homotopies--end-breaking-uniform-inverse`;
- `continuation-maps--index-zero-single-level`;
- `continuation-homotopies--composition-preglue-error`;
- `continuation-maps--index-one-level-control`.

Keep their original statements and same-selected-parameter assumptions. Replace the dependency by all seven original inputs, then perform transitive reduction only with full prerequisite reachability preserved. No count credit is asserted before an independently reviewed and validated integration.

## Exact source identities

These recomputed project hashes match accepted `projectSourceSha256` entries in `blueprint/evidence/native-coherent-local-fullness-acceptance.json`: status `PASS`, run `47711828853`, proof source commit `1b176899008d295609fba86092ae6dcac749e21d`.

| Source | SHA-256 |
| --- | --- |
| `JainFirst/ParametricTransversality.lean` | `46c99686fd35cbecdd6feacafe5c731c8ae62f0d02f50d73a20eb54d6348b952` |
| `JainFirst/Analysis/SeparableHilbertParameters.lean` | `fb067104c807c82180ebf46eb06e8bdf44a8fa9079449d809ae0d6f2f589b21f` |
| `JainFirst/Analysis/SmoothHilbertParameterBall.lean` | `54f9ee311313189d5dbbae45e3e8c33949a54a60ea96370ff90e23c44a98ef11` |

The parameter-space declarations are `JainFirst.Analysis.separableSpace_hilbertParameters` and `JainFirst.Analysis.secondCountableTopology_hilbertParameters`; the original Hilbert space is real `lp` over ℕ with exponent 2.

Pinned TauCeti was inspected read-only at revision `aa3cfad1274c06cff25f2b58848498b3c3f68d0f`. Its `TauCeti/Analysis/Fredholm/LevelSet/GlobalParametric.lean` has SHA-256 `d0069357bf72b5661d2002aa6d836cf67cc20c70f1f4c647503c78594f7df9e9`. It defines `IsRegularParameterOn` as surjectivity of `fderiv.comp inl` on the designated solution set and provides the open-domain congruence theorem above.

No compiler was invoked. No active graph, manuscript, source, existing evidence or committed publication tree was edited for this review. This is an exact reuse argument after the unchanged native inputs, not a claim that those inputs have been formalized.
