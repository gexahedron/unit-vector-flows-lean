# Local-trine phase inverse: normalization handoff

## Scope and ownership snapshot

Read-only review of main **`376422749839cdf2ddac7695dff573a588f49ae1`** (6 December 2026). At this snapshot, `gluing-uniqueness--trine-phase-slices` is marked Formalized, and **Quadradot explicitly claims `uniform-right-inverse--trine-phase-slice`**, in additive `NativeTrinePhysicalPhaseSliceInverse` sources. This note claims no action and proposes no change to the Lean sources, manuscript, or action contract.

The upstream action bounds the inverse of the original centre derivative **restricted to the physical phase slice**, equivalently the right inverse whose range is that slice. It does **not** require a uniform norm bound for the inverse of the phase map restricted to the derivative's kernel. These are different operators.

Coordination: [exact snapshot](https://github.com/gexahedron/unit-vector-flows-lean/blob/376422749839cdf2ddac7695dff573a588f49ae1/blueprint/coordination.md). Action wording: [exact catalogue](https://github.com/gexahedron/unit-vector-flows-lean/blob/376422749839cdf2ddac7695dff573a588f49ae1/blueprint/atomic/catalogue.json).

## Actual source APIs

All declarations below are in `JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices`.

- [`JainFirst/Pairwise/NativeTrinePhysicalPhaseSlicesAmbient.lean`](https://github.com/gexahedron/unit-vector-flows-lean/blob/376422749839cdf2ddac7695dff573a588f49ae1/JainFirst/Pairwise/NativeTrinePhysicalPhaseSlicesAmbient.lean): `scalarUnweightField` (line 58), `scalarRawRead` (75), `InteriorPhaseTest.ambientFunctional` (114), `InteriorPhaseTest.ambientFunctional_apply` (118), `InteriorPhaseTest.continuous_ambientFunctional` (132), `InteriorPhaseTest.ambientFunctional_apply_tube` (146), and `InteriorPhaseTest.ambientFunctional_apply_smoothJet` (160).
- [`JainFirst/Pairwise/NativeTrinePhysicalPhaseSlicesIndependence.lean`](https://github.com/gexahedron/unit-vector-flows-lean/blob/376422749839cdf2ddac7695dff573a588f49ae1/JainFirst/Pairwise/NativeTrinePhysicalPhaseSlicesIndependence.lean): `InteriorPhaseTest.sourceFunctional` (35) restricts the ambient functional to the literal moving `StripW1p` source; `InteriorPhaseTest.sourceFunctional_independent` (128) supplies independence, closedness, and codimension two.
- [`JainFirst/Pairwise/NativeTrinePhysicalPhaseSlices.lean`](https://github.com/gexahedron/unit-vector-flows-lean/blob/376422749839cdf2ddac7695dff573a588f49ae1/JainFirst/Pairwise/NativeTrinePhysicalPhaseSlices.lean): `OriginalComponentPhase.translation_one` is the integral normalization in the structure at line 57; `OriginalComponentPhase.physical_translation_one` (117) reads the original physical translation derivative in its original frame. `TrinePhysicalTwoPhaseSlices` (184) retains exact physical pullbacks and dual-norm continuity through the original source gauges. It contains no uniform bound for an inverse of a phase map on a kernel.

The literal ambient formula is

\[
\lambda_a(x)=\int\beta(z+(a,0))e^{-\delta|z_1|}
  \alpha\bigl(e(x_0(z))\bigr)\,d\nu(z).
\]

Here `x₀` is the **weighted raw value slot**, `β` is the fixed compact test, `α` its fixed covector, `e` the retained alignment, and `ν` the original open-strip measure. The factor `exp (-δ * |z.1|)` is explicit in the source.

## Derived norm-scaling advice — not a new compiled theorem

The following estimates are mathematical deductions from that formula. This review did not implement or compile them, and they must not be presented as additional Lean acceptance.

If the original test support satisfies `|z₁| ≤ B`, Hölder's inequality and translation invariance give

\[
\|\lambda_a\|\le
 e^{\delta B}\|\beta\|_{L^{4/3}}\|\alpha\circ e\|e^{-\delta|a|}.
\]

The raw-value projection and source-submodule inclusion have norm at most one. For the two original phases at `a = ℓ` and `a = −ℓ`, their combined map therefore satisfies, for some constant C > 0,

\[
\|\Lambda_\ell\|\le C e^{-\delta\ell}.
\]

Let `Aℓ : Eℓ → Y` be the original centre derivative and `Kℓ = ker Aℓ`. **If** the claimed transversality proof establishes that `Λℓ|Kℓ : Kℓ → ℝ²` is invertible, define the full-source map with its inclusion explicit:

\[
T_\ell:=\iota_{K_\ell}(\Lambda_\ell|_{K_\ell})^{-1}
 :\mathbb R^2\longrightarrow E_\ell.
\]

Since `Λℓ Tℓ = id`, the original positive weight implies

\[
1\le\|\Lambda_\ell\|\|T_\ell\|,
\qquad \|T_\ell\|\ge C^{-1}e^{\delta\ell}.
\]

A uniform unscaled bound on `Tℓ` would thus be wrong. This conclusion needs no assumption that approximate component translation vectors already belong to the exact centre kernel.

## Sufficient invariant estimate for the actual sliced inverse

For a seed right inverse `Qℓ : Y → Eℓ` with `Aℓ Qℓ = id` and `‖Qℓ‖ ≤ M₀`, set

\[
Q_\ell^{\mathrm{phase}}
 =Q_\ell-T_\ell\Lambda_\ell Q_\ell.
\]

Then `Aℓ Qphaseℓ = id` and `Λℓ Qphaseℓ = 0`. A sufficient **seed-relative** uniform estimate is

\[
\sup_{b,\ell}\|T_{b,\ell}\Lambda_{b,\ell}Q_{b,\ell}\|\le B,
\quad\text{which gives}\quad
\|Q_{b,\ell}^{\mathrm{phase}}\|\le M_0+B.
\]

The stronger bound `‖Tℓ Λℓ‖ ≤ C` gives `‖Qphaseℓ‖ ≤ (1+C)M₀`. The factorized estimate `‖Tℓ‖ ‖Λℓ Qℓ‖ ≤ B` also suffices: the expected exponential growth and decay cancel.

The **compositions** are invariant under every invertible phase-coordinate change: if `Λ̃ℓ = Dℓ Λℓ`, then `T̃ℓ = Tℓ Dℓ⁻¹`, hence `T̃ℓ Λ̃ℓ = Tℓ Λℓ`. Separate norm products are exactly invariant under a common scalar rescaling, not under arbitrary ill-conditioned basis changes.

An auxiliary normalization `Λ̂ℓ = exp(δℓ) Λℓ`, `T̂ℓ = exp(−δℓ) Tℓ` can be used for estimates. Keep the **original physical functionals and exact pullback identities literal** in the API; this normalization changes neither their common kernel nor the final projection/right inverse.

## Decision

There is **no paper or action-contract mismatch**. Uniform transversality must be proved through the correctly scaled composition (or an equivalent normalized estimate), not by demanding a uniform bound on the unscaled phase-kernel inverse. That work remains Quadradot's claimed lane. Our regional interface already permits its new inverse bound without comparison with `I.inverse_bound`.

For source integration, the `b973f8f2` to `37642274` GitHub comparison adds exactly five phase source files and metadata; it modifies no pre-existing Lean source or compiler/build configuration. This is source-delta evidence only, not additional compiler acceptance.
