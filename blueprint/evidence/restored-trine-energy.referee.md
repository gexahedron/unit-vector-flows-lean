# Independent source review: full retained restored-correction energy

Review date: 2026-12-05. Reviewer: `restored_correction_referee`.

**Verdict: source-math/full-contract PASS for the complete `strip-gluing--native-finite-energy` action. This is a source-review-only verdict.** No mathematical or scope gap was found. Kernel verification and the exhaustive elaborated-environment audit are separate evidence, described below.

## Exact final sources

The coordinator announced clean strict passes before this final report was pinned. I then re-read the final consumer in full, re-read the final exterior helper split, and verified the exact current hashes:

| Source under `JainFirst/Pairwise/` | SHA-256 |
| --- | --- |
| `NativeRestoredTrineEnergyBasics.lean` | `dcb51e38f55be3bd1f5308b6ada507aa3215c68e1e3662f8686be717bbd25139` |
| `NativeRestoredTrineExteriorEnergy.lean` | `2be201c6685a3dca54ccbab5e4db482382fb31981e3a8a6755fe8a0010a1887c` |
| `NativeRestoredTrineEnergy.lean` | `a99bfe392b221465b6b158b297ade6eff84c2c37d9d992a4125a273a64b5245b` |

Important inspected dependency pins remain unchanged from their substantive review reads:

| Source | SHA-256 |
| --- | --- |
| `JainFirst/NativePairedCompletedZeroEnergyReadout.lean` | `e40efbed34ef31c17706ba78490fc14b76e8e1e580e4a0516e0be2564a5a0fae` |
| `JainFirst/Pairwise/NativeRestoredTrineCorrection.lean` | `a88388682c4403ec873561ac464fd073f2ebf20f56ac5fad88101e705cb6192b` |
| `JainFirst/Pairwise/TrineHeightGluingCorrection.lean` | `9ff40ced1376817bc8920f710f78595e8e4579a67a94df70801eb854afcbdca7` |
| `JainFirst/Pairwise/TrineHeightGluingNonlinearTube.lean` | `228cd367cc82d5650810c92942f4e5cdba0e8d86597a39040dd2f3977ece7126` |
| `JainFirst/Floer/V4/PairExistence/SpatialSpliceInteriorRealization.lean` | `a15588b2bea90bc49d67efbba14d6ccc5f5b3b35c7a787fe0d296a8a03a4e812` |
| `JainFirst/Pairwise/TrineSpatialZeroEnergy.lean` | `28a2c2ef28b4be0f60713ac49f565a489e53cb1c88582c5c37875389243cdd1c` |
| `JainFirst/Floer/V4/PairExistence/SphereProductStripLongitudinalL2.lean` | `5f2c608c44debd9d0558ae6686b1234a0c08d79bc439f6bf37968e4308557213` |

I did not author, edit or compile any of the three energy implementation sources. Producer summaries and compilation claims were not substituted for reading their mathematical proofs.

## Full node and literal-map contract

The active node and the preserved Formalization-53-before record both state: “Prove finite original stripDensity energy for each recovered retained correction.” The active dependency is the original physical-smoothness action. The final theorem (Energy:86–143) has precisely the required universal statement:

```lean
theorem correction_finiteEnergy (hδ : 0 < δ) {rate K ρ ℓ : ℝ}
    (c : TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ) :
    IntegrableOn (stripDensity D (c.tube_data.tube.map c.correction)) Floer.openStrip
```

All original contextual data are retained: `D`, ordered input/middle/output chords, isolated-strip data `L` and `R`, `ψ`, `B`, `I`, the packet `c.tube_data`, weight `δ`, and correction `c.correction`. The theorem applies to every literal correction record, for arbitrary `rate`, `K`, `ρ`, and `ℓ` for which it exists. It adds no later-neck threshold, new packet, smaller ball, readout certificate, native-strip witness, or unknown-energy premise. It never assumes `c.offset = 0`.

The map in the conclusion is the literal original physical map; the existing correction `physicalMap` is definitionally `c.tube_data.tube.map c.correction`. No equality to a separately chosen native recovery is left as a premise.

## Original offset equation and positive-weight L²

The typed call at Energy:89–98 invokes `spatialOffsetSection_zero_actual_equation` with `c.offset`, its original `offset_eq`, the same packet's smooth coefficients/background, `coefficients_exact`, original region membership and `equation_zero`. Its coefficient arguments are forced by those original packet fields. This theorem handles the restored offset itself; it does not require the centre residual to vanish. It concludes the actual interior coordinate regularity and pointwise physical Hamiltonian CR equation for the same map and original `D`.

The canonical interior theorem works on the full ball of `T.radius`; its graph-membership proof uses the existing `value_ball` bound. In the retained packet, `tube.radius = I.radius`. No smaller physical tube is substituted in this invocation.

`completed_open_value_and_velocity_memLp_two` (Basics:59–78) obtains unweighted L² values and true longitudinal derivatives from the original positive-weight W¹,⁴ raw jet. The underlying `SquareIntegrable` theorems use the positive exponential weight, Hölder's inequality and finite strip width. The value is identified with the same continuous completed reader by its ae identity; the true derivative is identified with the actual completed weak derivative using the newly concluded interior smoothness. No L² or energy hypothesis on the unknown state is supplied.

## Reference-subtracted actual exterior formulas

The final exterior theorem (ExteriorEnergy:141–156) concerns the original unrestricted finite ambient formula

`Λ(χ(z + (a,0)), η(z))`,

with the same original native reference strip `u`, its transport `T`, and its component datum `C`. The known component's `background_jet` bounds the actual translated feature velocity by `‖C.background‖`. The compact feature range is the full original compactified strip feature range.

The centre formula is proved equal to the inclusion of `u.longitudinalShift a`, which preserves the same original datum, full ends, equation and existing reference finite energy. `trine_native_longitudinal_memLp_two` (Basics:124–127) transports that reference exactly through the original tuple/Pi regrouping and uses the original time-dependent tame geometry. This is energy of the known original component, not an energy assumption on the unknown correction.

I checked the canonical reference-subtracted derivative identity and compact differential bounds (`NativePairedCompletedZeroEnergyReadout`:49–204). The resulting estimate has the form

`|actual velocity| ≤ |reference velocity| + C B |η| + C |η_s|`.

The background-velocity bound multiplies the displacement. There is no positive constant integrated over an infinite exterior. Thus L² of the reference velocity, displacement and true displacement derivative gives L² of the actual exterior formula.

In the consumer, `η` is exactly `I.left_alignment (ξ z)` or `I.right_alignment (ξ z)`, for the same `ξ := c.tube_data.tube.fullBoundedValue c.correction`. The bounded linear alignments preserve both actual L² terms. The auxiliary finite bound `r = ‖alignment‖ · ‖ξ‖` is derived from this original bounded reader. It is not a reduction of the physical tube radius: `Λ` is globally smooth, and the original `trineSpatialResidualAmbient_eq_tube` identity holds for all fibre values, not only a smaller component ball.

## Both exteriors and compact neck, for every ℓ

Energy:123–141 derives exact equality of the literal whole physical map with the left formula for `s ≤ -1` and the right formula for `s ≥ 1`. It uses the same packet's `literal` field, the original completed-reader/tube identity and the exact definitions of `chordFlowSplicedTube_left/right`. The profile shifts are respectively `+ℓ` and `-ℓ`; the common unknown correction remains evaluated at `z`. No independent corrected component or new selected witness is introduced. These identities hold at every existing packet neck parameter `ℓ`, with no new eventual condition.

The already reviewed `correction_smooth` supplies closed-strip smoothness of that literal map, including both actual edges. Composing with the actual inclusion gives the ambient `γ`. `memLp_longitudinal_of_exterior_comparison` (Basics:137–192) bounds its within-strip longitudinal derivative on the compact set `[-2,2] × [0,1]`, then integrates only the compactly supported constant there. This set includes both seams `s = ±1`. On strict exterior points, equality on a neighbourhood inside the open strip gives equality of the actual Fréchet derivatives. Thus no unproved seam derivative or global constant-integrability assertion is used.

## Original physical density and scope

The final `trine_stripFiniteEnergy_of_longitudinal_memLp` invocation uses the exact same map, its closed-strip physical smoothness, the actual original physical PDE and the derived ambient longitudinal L² bound. I checked its exact tuple/Pi equation and density transport and the underlying sphere-product density bound. On the true equation, the absolute value of the original `stripDensity D` is bounded by a fixed multiple of the squared longitudinal ambient derivative. Integrability is therefore for the original physical density and original datum, not a surrogate norm or coordinate energy.

No mathematical/full-contract gap was found. This proves the complete stated energy action. It does not by itself construct a `Strip` record, prove energy additivity/convergence, parameter regularity, quotient uniqueness, index identification or collars; those are separate actions and must not be inferred from this result alone.

A textual check of the final three implementation sources found no axiom declaration, `sorry`, `admit`, `sorryAx`, unsafe proof bypass, `native_decide`, or leftover trace instrumentation. This is not a recursive elaborated-environment audit.

## Kernel status: separate from this verdict

The coordinator announced a clean strict pass for final Energy SHA `a99bfe392b221465b6b158b297ade6eff84c2c37d9d992a4125a273a64b5245b`, with the Basics and Exterior hashes above unchanged. I also read the exterior strict receipt as provenance. I ran no compiler and did not independently verify a full kernel/artifact lineage or recursive axiom table.

The coordinator is separately refreshing current Basics → Exterior → Final dependency bindings before the exhaustive actual-origin/exported-public-head/recursive-Std3 audit. This source-review PASS must remain distinct from that audit and its proof-credit decision. The exact three-source map and report SHA are bound in `referee-verdict.json`.
