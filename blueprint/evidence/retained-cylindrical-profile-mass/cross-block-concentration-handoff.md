# Cross-block boundary handoff: the concentration bridge

**Planning only. No theorem was implemented or compiled, no action status changed, and no claim was made.** Snapshot: `a36bf0d6cc5575891dbb517845ae62de3bb29502`, incorporating main `90e1dd7d`. The boundary action has no active claim in this snapshot; its next owner must check current coordination before claiming. Existing Quadradot, Antigravity, ecb52 and other lanes remain untouched.

## Finding

**The necessary generic analytic theorem already exists.** [`Confined.exists_native_concentration_cost_confined`](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Unconditional/CrossBlock/Compactness/Concentration.lean#L74) takes bounded-energy, zero-Hamiltonian native strips confined to one compact target region, closed Lagrangian labels, a smooth ambient embedding/immersion, closed-strip points converging to `z₀`, and divergence of the full embedded within derivative. It concludes one positive `χ` of the **original** `Strip.complexDensity` in every ball about `z₀`, eventually along the sequence. Interior and both boundary edges are covered. This is exactly the mass predicate in [`CrossBlock.Concentrates`](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Unconditional/CrossBlock/Interface.lean#L128) once its witnesses are packaged.

Use the **confined** theorem: the cylindrical target and complete labels are noncompact. No new sphere/disc extraction or mean-value theorem is needed for this implication. Its existing [P5b source audit](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Unconditional/CrossBlock/Compactness/AuditP5b.lean#L21) records only the standard three axioms. The missing attachment is the retained-member geometry plus recentering/subsequence bookkeeping. The manuscript's [cross-block argument in §3.1](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1239) and the explicit [NodeSummary consumer boundary](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Unconditional/CrossBlock/NodeSummary.lean#L115) locate this obligation.

## Exact reusable suppliers

| Required input or identification | Existing source API |
| --- | --- |
| Same original incoming datum and positive weight | [`RetainedSelectionWindows`](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Pairwise/NativeCylindricalSelectedAllStripRegularity.lean#L81): use exactly `S.inSelect s hs b`, with `hs : edge ∉ s`, `A := retainedData hQ T p s b`, and the same original `δ`. Do not rerun the packet selector. |
| Common energy for a full-index-two fixed-ended sequence | [`RetainedMember.retainedData_incoming_relativeChainEnergyIndex`](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Unconditional/CrossBlock/Energy/RetainedMemberEnergyIndex.lean#L116) supplies `hEI` for that exact selection. Then [`NativeCylindricalRigid.energy_eq_first_of_constant_index`](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Pairwise/NativeCylindricalRigidConcentration.lean#L68) gives `E(u n) = E(u 0)`. No separate energy bound premise is needed. |
| Compact full-target region | [`ActualFamily.incoming_strip_mem_commonWindow`](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Pairwise/NativeCylindricalAdmissibleWindowFamily.lean#L108) with `retainedFamily hQ T p s` and [isCompact_commonWindow](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Pairwise/NativeCylindricalAdmissibleWindowGeometry.lean#L46) gives `K := (commonWindow (bufferedWindow T) ×ˢ univ) ×ˢ univ`, including both sphere factors and all remaining darts. |
| Exact embedding | [`Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry`](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Unconditional/CrossBlock/Compactness/Cylinder.lean#L70) supplies the full ambient isometry; its `SmoothEmbedding.isImmersion` supplies smooth immersion. Use the complete embedding, not only the planar projection. |
| Actual labels and zero Hamiltonian | [`lowerEmbedding_range` / `lowerEmbedding_isLagrangian`](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Pairwise/CylindricalGraphBraneAttachmentLower.lean#L114), [`upperEmbedding_range` / `upperEmbedding_isLagrangian`](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Pairwise/CylindricalGraphBraneAttachmentUpper.lean#L63), and [`retainedData_hamiltonian_zero`](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Unconditional/CylindricalAlignedMembers/Readback.lean#L46). Closedness is supplied by [`isClosed_cobordismFixedBoundaryLower`](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Unconditional/CrossBlock/Mass/BubbleCostLower.lean#L61) and `Confined.isClosed_cobordismFixedBoundaryUpper_literal`, using the actual factor range closedness. |
| Recenter while retaining complete chord paths | [`Strip.longitudinalShift`](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Floer/StripLongitudinalShift.lean#L59) has result type **`Strip A input output`**. [`Strip.longitudinalShift_fderivWithin`](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/NativeStripShiftDerivative.lean#L28) identifies the full derivative at `x` with the original derivative at `x + a`, including the edges. |
| Density, energy and confinement under recentering | [`longitudinalShift_complexDensity`, `_mass`, `_energy`](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/NativeStripShiftMass.lean#L77) preserve the original density, unit-Jacobian mass and total energy. [`Strip.range_longitudinalShift_subset`](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Unconditional/CrossBlock/Compactness/Basic.lean#L58) preserves `K`. |
| Full index of the shifted strip | [`CrossBlock.levelIndex_longitudinalShift`](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Unconditional/CrossBlock/TotalIndex.lean#L151) derives equality from the same `hEI` and exact shift energy. No operator-conjugacy proof or replacement section selection is required. |
| Compact height subsequence | `isCompact_Icc.isSeqCompact` returns `t₀ ∈ [0,1]`, a strictly increasing `σ`, and convergence; see its [existing confined use](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Unconditional/CrossBlock/Compactness/BubbleGaps.lean#L66). The [confined neck proof](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Unconditional/CrossBlock/Compactness/Necks.lean#L152) already contains the same `s := z.re`, `x := z - s`, shifted derivative and compact-region calculations. |

The private [`retainedData_retainedChain_of_profile`](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Pairwise/NativeCylindricalProfileMass.lean#L92) is a precise **wiring reference**, not a public theorem to call: reuse its public closedness/Lagrangian/window suppliers. The concentration bridge itself needs neither finite chord enumeration, transversality, regularity nor the `2π` bubble-cost theorem.

## Minimal proposed attachment

Fix the original `hQ,T,p,S,δ,s,hs,b` and literal incoming labels. Abbreviate `ι := cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge)` and `m` as `levelIndex` of **`S.inSelect s hs b`**. A useful schematic statement, not compiled code, is:

```lean
(u : ℕ → Strip A input output)
(hTwo : ∀ n, m (u n) = 2)
(z : ℕ → ℂ) (hz : ∀ n, z n ∈ complexStrip)
(hBlow : Tendsto
  (fun n ↦ ‖fderivWithin ℝ (ι ∘ (u n).complexMap)
    complexStrip (z n)‖) atTop atTop) :
∃ σ : ℕ → ℕ, StrictMono σ ∧
  Concentrates (RemainingDart edge)
    (fun n ↦ (u (σ n)).longitudinalShift ((z (σ n)).re))
```

Prefer retaining the explicit stronger witnesses too: `t₀ ∈ Icc 0 1`, convergence of `(z (σ n)).im` to `t₀`, `χ > 0`, and the eventual original-density inequality in every ball centered at `t₀ • Complex.I`. These make the claimed subsequence and physical center reviewable.

Proof plan: obtain `hEI` and `E(u n) ≤ E(u 0)`; extract the strictly increasing height subsequence; set `a n := (z (σ n)).re`, `v n := (u (σ n)).longitudinalShift (a n)`, and `x n := z (σ n) - (a n : ℂ)`. Then `x n = (z (σ n)).im • Complex.I`, so `x n → t₀ • Complex.I` inside the closed strip. Shift energy and range supply the original bound and `K`. Rewrite the derivative with `longitudinalShift_fderivWithin` and `sub_add_cancel`; apply the existing confined concentration cost and package `Concentrates`. Nothing rescales the energy density or the selected weight.

If the input is failure of an eventual derivative bound for an already supplied sequence, the neck proof supplies `ν n ≥ n` with derivative `> n`. Retain strict original indices by first applying [`Filter.strictMono_subseq_of_id_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/AtTopBot/Finite.lean#L84), then the height subsequence; compose the strict maps explicitly.

## Immediate paper-facing consumer: a uniform derivative bound

For the same fixed full chords and `hCross : CrossIncomingEnds (bufferedWindow T) input output`, the useful conclusion is

```lean
∃ C : ℝ, ∀ u : Strip A input output, m u = 2 →
  ∀ z ∈ complexStrip,
    ‖fderivWithin ℝ (ι ∘ u.complexMap) complexStrip z‖ ≤ C
```

Assume its negation. For each natural `n`, choose an actual strip `u n` of full index two and `z n` in the closed strip with derivative norm `> n`. This gives derivative divergence; the previous attachment gives concentration of the strict translated subsequence. Every translated strip still has the same `A,input,output`; `levelIndex_longitudinalShift` and the supplied `hTwo` keep its selected index two. Apply [`selectedStageCrossIncomingNoConcentration`](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36bf0d6cc5575891dbb517845ae62de3bb29502/JainFirst/Pairwise/NativeCylindricalProfileMassSelected.lean#L130) to that sequence at the same `S,s,b`, using the retained regularity witness already supplied by the original selector. Contradiction. The argument works even if no strips exist and needs no separate individual-strip derivative bound.

This consumer depends on successful acceptance of our current selected assembly; its existence in the source snapshot is not a new acceptance claim. Retain the selector's actual `β,rate,δ,F,aL,p*,S,b*` rather than choosing a second packet.

## Remaining alignment work and scope

The wrapper is not elaborated. Remaining Lean work is explicit type alignment: use `lowerEmbedding_range` and `upperEmbedding_range` with the symmetry expected by the generic supplier; identify `originalMovedLower_eq_finalLower` exactly as in the existing wiring; install the same cylindrical-trace chart/manifold instances; and use the explicit full-ambient smoothness/immersion. The index is attached to a chosen section family, so shift invariance must use `hEI`, not `rfl`. These obligations have visible suppliers; no missing generic analytic theorem was found.

The proposed attachment would discharge the gradient-blowup/concentration bridge and supply a strong derivative estimate. It does **not** construct the full index-two compactification, classify all broken ends, prove cylindrical gluing/recovery or collars, or identify the weighted boundary count. Those remain the broad `cross-block-equation--index-two-boundary` work. The argument is for fixed `StripData A`; it does not extend longitudinal symmetry to the genuinely source-dependent continuation equations owned elsewhere.
