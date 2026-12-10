# Independent review: generic Newton continuity and two slice assemblies

## Review status and verdict

This is the external-reuse reviewer's own reconstruction of the completed mathematical and declaration-level review. It is separate from the proof-reduction author's `proof-newton-review.md`. The original source review used project baseline `188fe6093c418124f56034e20da6e59f71b024e6`. The execution environment subsequently reset. This document does not assert that interrupted postintegration comparisons succeeded, nor that the rebuilt source was freshly compiled. A fresh metadata/source check must accompany the final integration.

**Accept four retirements**, subject to the precise surviving producer contracts below:

| Retired Open action | Reason the action is a direct deduction |
|---|---|
| `continuation-homotopies--composition-coherent-corrections` | Apply already formalized pointwise Newton existence and fully abstract moving-source zero continuity, with a zero-dimensional phase space. |
| `continuation-homotopies--end-breaking-coherent-corrections` | Apply the same existing theorems to the original state/displacement product source and retained scalar phase kernel. |
| `continuation-maps--breaking-slice-closeness` | Compose retained physical normalization, original preglue closeness, original nearby coordinates, phase readback and native-zero readback for the same sequence and necks. |
| `collar-coverage--disc-slice-closeness` | Compose retained disc normalization, already proved whole-square closeness for the supplied reading, retained original nearby coordinates, slice readback and original residual realization. |

The two selector retirements require correcting the local equation-continuity domains to cover a common nonlinear ball. They genuinely permit dropping continuity of the state derivative as the neck varies. They do not prove any original inverse, residual, nonlinear, source-gauge, phase or native-geometry producer.

**Reject retirement of either H native-continuity action under the current contracts.** The current producer wording does not already identify every actual tube with a fixed smooth readout of continuously varying retained features. Also retain both H value-uniqueness actions: a source-norm quadratic Newton estimate does not give the regional small-value absorption estimate those actions require.

## 1. Existing pointwise theorem and its exact role

The source is [StripGluingNewton.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/188fe609/JainFirst/StripGluingNewton.lean), declaration `JainFirst.StripGluing.exists_unique_zero_in_slice`.

It accepts a complete normed source E, an equation `f : E → F`, a continuous linear map `D : E →L[ℝ] F`, and an **exact** right inverse `Q : F →L[ℝ] E`. The decisive premises are:

- `D.comp Q = id` and `‖Q‖ ≤ B`;
- nonnegative B, C and r;
- for the remainder `N(x) = f(x) - f(0) - D(x)`, the estimate `‖N(x)-N(y)‖ ≤ C (‖x‖+‖y‖) ‖x-y‖` on the closed r-ball;
- `4 B C r ≤ 1`;
- `B ‖f(0)‖ ≤ r/2`.

It produces a zero in the original closed r-ball and `range Q`, with norm at most `2 B ‖f(0)‖`, uniqueness within that same ball and slice, and convergence of the Newton/Picard iteration started at zero. It does not assert whole-source uniqueness when D has a kernel. No estimate may be transferred to a recentered weight or different coordinate source without a proved adapter.

The uniform-inverse producers must supply the actual exact inverse required here. If an analytic construction first produces an approximate inverse, its Neumann-series repair and final norm bound remain part of that producer. There is no new approximate-inverse escape hatch in the proposed retirement.

## 2. Existing moving-source theorem needs joint C0 only

The key declaration is

`JainFirst.Unconditional.TrineCoherentCorrections.continuousAt_symm_sliceZero`

in [Unconditional/TrineCoherentCorrections/Newton.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/188fe609/JainFirst/Unconditional/TrineCoherentCorrections/Newton.lean).

Its namespace does not restrict its type to a particular trine geometry. It is abstract in a topological parameter P, a base parameter p₀, arbitrary moving normed sources `E p`, one fixed source X, and one fixed target Y. The reviewed premise map is:

| Generic input | Required content |
|---|---|
| Original source gauges | `g p : X ≃L[ℝ] E p`. |
| Norm reader | Continuous linear readers `reader p : X →L[ℝ] Z` into one fixed normed space, with the exact identity `‖g p w‖ = ‖reader p w‖`. |
| Gauge control | Reader continuity at p₀ and a locally uniform bound for the inverse gauges. |
| Original Newton data | Equations f p, linearizations D p, exact right inverses Q p, and the same uniform B, C and r inequalities in the original moving norms. |
| Finite-dimensional phase | `Λ p : X →L[ℝ] V`, continuous at p₀ and surjective there, with finite-dimensional V. |
| Slice-to-phase direction | `Λ p (g_p⁻¹ (Q_p y)) = 0`. |
| Phase-to-slice direction | `Λ p w = 0 → g_p w ∈ range Q_p`. |
| Chosen zeros | Already selected xₚ solving fₚ=0, lying in the original r-ball and `range Qₚ`; the base zero is strictly inside the ball. |
| Equation continuity | Joint continuity of `(p,w) ↦ fₚ(gₚ w)` at `(p₀,gₚ₀⁻¹ xₚ₀)`. |

The theorem concludes continuity of the pulled-back selected zeros. It does not ask for continuity of Dₚ, Qₚ, a family of inverse operators, or parameter differentiability.

The proof uses the already proved quantitative estimate `norm_sub_le_of_sliceZero`: if zₚ is a test point in the original slice and r-ball, then `‖xₚ-zₚ‖ ≤ 2 B ‖fₚ(zₚ)‖`. A finite-dimensional right inverse of the base phase map supplies nearby phase-kernel corrections internally. Thus construction of a separate continuous family of correction operators is unnecessary.

The source's [Audit.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/188fe609/JainFirst/Unconditional/TrineCoherentCorrections/Audit.lean) prints the standard three Lean axioms for this theorem. This review is a source audit of the existing result, not a new successful compilation receipt.

A related already available wrapper is `ContinuationCoherentCorrections.continuousAt_carried_zero`, with `phase_surjective_of_ne_zero`, in [ContinuationCoherentCorrections/Continuity.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/188fe609/JainFirst/Unconditional/ContinuationCoherentCorrections/Continuity.lean). Its documentation explicitly warns about a base-dependent unspecified ball that need not contain the selected zero.

## 3. Norm readers and inverse-gauge bounds are supplied by existing source-gauge machinery

The weighted source is a closed subspace of the raw-jet space `Lp (V × V × V) 4 (volume.restrict openStrip)`. Composing the original source equivalence with this closed-subspace inclusion gives the fixed-target reader. Equality of the raw-jet norm with the source norm gives the required exact norm identity.

In [TrineSpatialGluingGaugeFamilyOperators.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/188fe609/JainFirst/Pairwise/TrineSpatialGluingGaugeFamilyOperators.lean), the namespace `ContinuousWeightedSourceGaugeFamily` includes `continuous_sourceEquiv_reader`, `sourceEquiv_forwardAmbient`, `sourceEquiv_inverseAmbient`, `continuous_ambient`, and `sourceEquiv_base`.

The source [ContinuationCoherentCorrections/GaugeContinuity.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/188fe609/JainFirst/Unconditional/ContinuationCoherentCorrections/GaugeContinuity.lean) includes `sourceGauge_inverse_norm_le` and `continuousAt_sourceGauge_zero`. These derive the relevant readers and locally bounded inverse-gauge norms from the retained `ContinuousWeightedSourceGaugeFamily`.

The end source-identification prose must specify the topology these results require: the forward and inverse matrix-coefficient fields, and their longitudinal and transverse first derivatives, vary continuously in the bounded-function norm. Bare pointwise continuity in R would not suffice. This clarification describes the existing source-gauge family's mathematical contract; it does not ask for state-derivative continuity of the nonlinear equation.

## 4. Composition application: no artificial phase premise

For composition, take Eₚ to be the original weighted source Xₚ. Take Qₚ to be the inverse supplied by `composition-uniform-inverse`. Since the linearization is an isomorphism on the entire source, `range Qₚ` is the whole source.

Use the zero-dimensional real vector space for V, for example `Fin 0 → ℝ`, and the zero phase map. That map is surjective because its target is the zero space; both slice clauses are automatic. No nonzero scalar phase functional is required or introduced.

Use the original source gauges and the raw-jet norm readers just described. The original residual-decay and nonlinear-remainder actions provide the pointwise Newton bounds. The corrected original equation-continuity producer supplies joint C0 on a common ball containing the selected zero. The generic theorem then supplies continuity of these already selected corrections.

## 5. End-breaking application: keep the original sigma coordinate

For an end e and large R, take Eᵣ to be the original product `X_e,R × ℝ`, with sigma the retained physical homotopy displacement. Use the original product norm. The fixed-source gauge is the original state gauge times the identity on sigma; the reader is the raw-jet state reader times the identity. Product norms preserve the exact norm-reader identity and the local inverse bound.

The retained phase-zero slice is `K_e,R × ℝ`. The restricted joint derivative is an isomorphism from that slice to the original target. Let Qᵣ be its inverse followed by the isometric inclusion into the product source. Then DᵣQᵣ=id, its norm bound is the original inverse bound, and `range Qᵣ = K_e,R × ℝ`. This last equality uses surjectivity of the restricted derivative; it is not inferred merely from being a right inverse.

Take V=ℝ and the pulled-back phase

`Λ_R(w,σ) = λ_e,R(g_R w)`.

It ignores sigma. The retained nonzero scalar phase functional is onto ℝ; continuity is in the dual/operator norm specified by the phase producer. The two slice clauses follow exactly from the retained identity `K_e,R = ker λ_e,R` and the range identity above.

The original gauges need not preserve the phase kernels. To see the finite-dimensional correction explicitly, let `ell_R = λ_e,R ∘ g_R`, choose v with `ell_a(v)=1`, and shrink around a so `ell_R(v) ≠ 0`. On `ker ell_a`, the map

`P_R x = x - (ell_R(x)/ell_R(v)) v`

lands in `ker ell_R`. Its inverse on `ker ell_R` is `P_a y = y - ell_a(y) v`. Both identities follow directly by substitution. The existing generic theorem performs this correction internally; no new family of kernel gauges or inverse-operator continuity obligation must be created.

The same retained sigma coordinate is used throughout. It varies with the selected solution and is not asserted to remain constant. Its allowed interval belongs to the original joint coordinate chart and is respected by the common ball.

## 6. Exact surviving equation-continuity contracts

The old statement “for each base a there is some positive radius ρₐ” is insufficient. A selected zero can lie outside that radius. Exponential decay of its norm does not repair this when ρₐ is arbitrary and can decay faster.

The corrected contract must put the common radius before both the member and the base parameter, and must concern the actual equation on the same nonlinear coordinate region and original target. Suitable precise wording is as follows.

### Composition

There exist N and ρ>0 such that, for every retained composition member b and every base neck a≥N, the retained source-gauge family based at a can be restricted to a neighbourhood J of a in the admitted neck ray so that

`(τ,y) ↦ F_b,τ(g_b,a,τ y)`

is jointly continuous on `J × closedBall_X_b,a(0,ρ)`, using the original L4 residual target realization and norm. The original gauge is the identity at τ=a. Every state in this domain is in the original admissible nonlinear coordinate region. The later Newton radius is chosen strictly smaller than ρ.

No assertion of continuity in τ of the state derivative is needed. Differentiability and estimates at each fixed τ remain the existing original nonlinear producer's task.

### End-breaking

There exist N and ρ>0 such that, for every retained end e and every base neck a≥N, the retained source-gauge family based at a can be restricted to a neighbourhood J of a in the admitted ray so that

`(R,(y,σ)) ↦ F_e,R(g_e,a,R y, σ)`

is jointly continuous on `J × closedBall_(X_e,a × ℝ)(0,ρ)`. In particular, the ball condition is explicitly `‖(y,σ)‖ ≤ ρ` in the original product norm. The state gauge is the identity at R=a, and the sigma coordinate is the identity throughout. All pairs lie in the original joint nonlinear coordinate region and the retained sigma interval; the target is the original L4 realization and norm.

This is a common product ball, not a state ball with an unconstrained displacement. Again, state-derivative continuity as R varies is not required.

### Source-identification topology

For the retained end source gauges, require that the forward and inverse coefficient fields and their longitudinal/transverse first derivatives are continuous in the bounded-function norm, exactly as encoded by `ContinuousWeightedSourceGaugeFamily`. Keep the original same-source, base-identity, trace and weight requirements. Do not silently substitute pointwise coefficient continuity or different weighted spaces.

## 7. Uniform radii, strict interior and residual bounds

Let ρ_N be a common radius for the original nonlinear remainder estimates, ρ_C a common radius in the corrected C0 contract, M>0 a common exact inverse bound, K≥0 a common remainder constant, and `C exp(-κ R)` the residual bound, with κ>0. The finite retained family permits taking maxima/minima of its already provided constants.

Choose r>0 so that `r < min(ρ_N, ρ_C/4)` and `4 M K r ≤ 1`; imposing `r ≤ 1/(8 M (K+1))` is one explicit safe choice. For end-breaking also place the product ball strictly inside the finite minimum of the original sigma intervals. Raise the common neck threshold until `2 M C exp(-κ R) ≤ r/2`.

Pointwise Newton existence now yields each chosen zero with norm at most r/2. Hence the selected base zero is strictly inside the r-ball and inside the common C0 domain. At the base, the source gauge is the identity. The existing local reader/inverse-gauge controls allow shrinking J if necessary; a local inverse bound 2 can be used after normalizing at the base identity. These choices do not require new uniform geometry over an unbounded neck range.

Crucially, the generic theorem uses the original moving-space Newton estimates. There is no need to transform the full nonlinear quadratic estimate or the inverse family to fixed coordinates and prove their continuity. The original target realization is retained. If a target is represented through nonisometric coordinate transport, the already required frame-transport norm bound must be used explicitly; no unproved isometry or changed weight is allowed.

The original equation-continuity actions fed only the coherent selectors and the retained value-uniqueness actions. Fixed-parameter differentiability remains available through the nonlinear/section producers. None of those surviving uses requires derivative-in-neck continuity.

## 8. Why native continuity and regional value uniqueness remain

`EquationGaugeReaders.continuous_actualSourceGaugeValues` supplies actual value-reader continuity from the retained continuous weighted source gauges. It does not, by itself, prove continuity of the nonlinear physical tube map.

`NativeTube.continuous_familyNativeMap` also requires the exact fixed smooth readout and continuous feature input. The reviewed H frame wording supplies bounded boundary-compatible tubes/spliced transports and certain continuous preglue/core first-jet data, but does not already specify the full exact readout identity. A nonlinear term such as a parameter-discontinuous coefficient multiplying x² can leave the centre and linear data unchanged. Thus continuity of those restricted data is not enough to conclude continuity of the full tube. An equation residual's C0 continuity likewise does not identify physical-map continuity. Retain the composition and end native-continuity actions.

Pointwise Newton gives uniqueness for zeros small in the original source norm and lying in the selected slice. The coverage arguments also need uniqueness for regional zeros with a small physical value norm, and, for end-breaking, small sigma. The extra regional absorption estimate is not the same premise. Retain both H value-uniqueness actions and their current original source/region contracts.

## 9. Continuation-breaking slice-closeness assembly

The retained inputs compose for the same sequence without a new correction choice or a new compactness extraction:

1. `breaking-phase-normalization` supplies the original necks Rₙ→∞ and vanishing retained physical phase.
2. `breaking-preglue-closeness` supplies whole compactified-square distances dₙ→0 at those same necks.
3. `breaking-nearby-coordinates` gives original regional weighted states yₙ, literal equality of the original tube maps with the native strips, and value norm at most C dₙ.
4. `breaking-phase-slice` reads the retained physical normalization as `λ_Rₙ(yₙ)=0`.
5. `breaking-native-zero-readback` gives `F_Rₙ(yₙ)=0` from that literal map identity and regional membership.

The declaration `nearby_original_contract` in [ContinuationNearbyCoordinates/Consumer.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/188fe609/JainFirst/Unconditional/ContinuationNearbyCoordinates/Consumer.lean) exposes the threshold, same-source region/core, original map equality and value bound. The native-zero result accepts arbitrary retained frames, so the assembly does not reselect frames.

Convergence of dₙ proves the requested eventual value tolerance, and Rₙ→∞ proves the requested eventual neck bound. No Sobolev-smallness is inferred from C0-smallness. If the preglue-closeness producer is Conditional in the reconciled upstream, its exact conditional hypotheses must remain inherited unchanged; this assembly does not discharge them.

## 10. Disc slice-closeness assembly

`disc-slice-normalization` supplies the same translations, scales, retained physical normalization zero and normalized original reading. The already proved `ordinaryWholeSquareClose_of_suppliedReading` and `trineWholeSquareClose_of_suppliedReading` in [DiscCollarPreglueCloseness/PaperApplication.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/188fe609/JainFirst/Unconditional/DiscCollarPreglueCloseness/PaperApplication.lean) accept the supplied original reading, its node and its scales. They do not force a new reading choice.

`retained_joint_coordinates_original_contract` in [DiscSliceCoordinates/Consumer.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/188fe609/JainFirst/Unconditional/DiscSliceCoordinates/Consumer.lean) accepts the same W and uniform-frame packet. It gives a state in the same measured source and coordinate region, literal native-map identity, and value norm at most C times the physical distance. Its scale range `0 < ε ≤ 1` holds eventually because the retained positive scales tend to zero.

`disc-slice-inverse` identifies the retained physical normalization kernel with the original slice K. `disc-face-sections` identifies the actual residual with the native equation. Combining these gives slice membership and zero residual for the same states. Again, only the stated value norm tends to zero; no stronger source-norm assertion is smuggled in.

## Final acceptance boundary

These four actions are genuine direct deductions from existing formalized generic theorems and their surviving original producers. The two common-ball corrections and bounded-function topology clarification are necessary, visible contract repairs. They remove a separately demanded derivative-in-neck continuity proof rather than concealing it in an adapter.

This review accepts the mathematical reduction described above. It does not certify fresh source hashes, graph counts, active action digests, the final three correction snapshots, or a rebuilt paper after the environment reset. Those are separate integration checks. No extra Open action, conditional hypothesis, nonlinear readout premise, inverse-operator continuity assumption, recentered weighted source or replacement compactification topology is authorized by this acceptance.
