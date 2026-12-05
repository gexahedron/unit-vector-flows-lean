# Independent source review: retained restored-offset physical smoothness

Review date: 2026-12-05. Reviewer: `restored_correction_referee`.

**Verdict: source-review PASS for the complete active `glued-solution` smoothness action, conditional on successful exact-source kernel verification. This is a source-review-only verdict.** I found no mathematical or contract weakening in the four reviewed additions. Kernel status is stated separately below; this report is not a compilation or axiom-audit certificate.

## Exact source identity

SHA-256 was read from the workspace before the review and checked again after the substantive source reads:

| Source under `JainFirst/Pairwise/` | SHA-256 |
| --- | --- |
| `NativeRestoredTrineBackground.lean` | `43aa32b89fab6a792bfa7bff27870915715672e58e37c38d6ebb5508bae7084a` |
| `NativeRestoredTrineGeometry.lean` | `2c28af59584f5d313461cddd2bd736ff251cdad765b8c7bcfb4995b02e957579` |
| `NativeRestoredTrinePhysical.lean` | `a012b229d35208bd15ebf5280e99073c988b6901a6fddbf06feb06caec9dafbd` |
| `NativeRestoredTrineCorrection.lean` | `a88388682c4403ec873561ac464fd073f2ebf20f56ac5fad88101e705cb6192b` |

Import-only refresh: the author added the ordinary import `JainFirst.Floer.V4.PairExistence.SpatialStripCompletedTrace` to expose the already used completed-trace theorem. Removing exactly that one import line from the new Correction bytes reproduces the previously reviewed SHA-256 `e93d5e9cd7d958e2a18c798ad2073ed912a3b7eb24d80cf3ee93b0915dd9f1b9`. Thus no theorem header, proof body, or other source content changed in this refresh; the source-math/full-contract verdict is retained. The final strict retry remains separately pending.

The canonical regularity source examined was `JainFirst/NativePairedCompletedZeroRegularity.lean`, SHA-256 `db3f0e833c3ed2617144ee862e4d23e69d99cdaadb5bc5479167f4d7165ff3fd`. Its relevant declarations are in `JainFirst.NativePairedCompletedZero`.

Original contract sources examined:

| Source | SHA-256 |
| --- | --- |
| `JainFirst/Pairwise/TrineHeightGluingCorrection.lean` | `9ff40ced1376817bc8920f710f78595e8e4579a67a94df70801eb854afcbdca7` |
| `JainFirst/Pairwise/TrineHeightGluingNonlinearTube.lean` | `228cd367cc82d5650810c92942f4e5cdba0e8d86597a39040dd2f3977ece7126` |
| `JainFirst/Pairwise/TrineSpatialGluingNonlinearWhole.lean` | `02d828c20e0675221bc16bb7c9dc0b89c2c38dedf3f0823b34b422d5449e3bc0` |
| `blueprint/milestones.json` | `73e6ec6c6a3a0e4e94506b0a98b303e402c821178fbff91dfee646c798167570` |
| `blueprint/atomic/before-milestones.json` | `be1c358b3fc9d87b46179eb10f4ef9eb44c12128fb884608b2cc6fb234a573d4` |
| `blueprint/atomic/history/formalization53-before/milestones.json` | `cdf1d63bc30916d7e4692b43dafe32c6457c77a80aa3256a171e8971118dcf04` |

I read the root `AGENTS.md`. I made no Lean-source, build, Git, or blueprint changes. This report is the only file written by this review. Producer summaries and existing receipts were not used as proofs.

## Full mathematical contract

The active node is “Recover a smooth physical correction”: “The retained completed correction has a smooth physical representative equal to its literal restored-offset map.” Its stated assumptions retain the same `I`, `Packet`, original positive weight, and restored physical offset. The same atomic statement is preserved in the Formalization-53-before record.

`NativeRestoredTrineCorrection.correction_smooth` (lines 83–104) has exactly the required substantive conclusion:

```lean
theorem correction_smooth (hδ : 0 < δ) {rate K ρ ℓ : ℝ}
    (c : TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ) :
    ContMDiffOn 𝓘(ℝ, Point) I₃ ∞
      (stripMap (c.tube_data.tube.map c.correction)) Floer.closedStrip
```

The contextual data are the original `D`, ordered input/middle/output chords, isolated strips, `L`, `R`, `ψ`, `B`, and `I`. No fresh choice of any of them occurs. `rate`, `K`, `ρ`, and `ℓ` are arbitrary parameters for which the literal retained correction record exists. There is no extra later-neck hypothesis and no restriction to a specially chosen correction.

The original record (lines 69–97 of `TrineHeightGluingCorrection.lean`) contains the completed correction, its original tube-region membership, its actual offset-section zero, and its corresponding weak CR equation. It contains no smoothness of that unknown correction, native-strip witness, finite-energy witness, physical readout, or zero-offset premise. The consumer uses `c.weak_equation` and `c.correction_region` already belonging to this exact record. It neither discards nor replaces `c.offset`; in particular it applies unchanged when the original offset is nonzero.

The conclusion names the literal map itself. This is at least as strong as producing a smooth representative equal to it: take that same map as representative. The existing `TrineHeightGluingCorrectionData.physicalMap` in `TrineHeightGluingConvergence.lean:61–63` is definitionally `c.tube_data.tube.map c.correction`. No equality to a separately selected representative is left to prove.

## Whole original radius and known coefficient smoothness

`physical_weak_bootstrap` uses `r := S.radius` and `hrS := le_rfl` for both canonical bootstraps (`NativeRestoredTrinePhysical.lean:59–73`). The strict bound `‖S.fullBoundedValue b‖ < S.radius` is derived from `hb : b ∈ S.region` using `region_eq_fullBoundedValue_preimage` (lines 55–58). It is not a new smallness premise.

For `c`, `S` is exactly `c.tube_data.tube`. The original packet type makes `tube_data.radius_eq : tube.radius = I.radius`; no reduced-radius packet is constructed. Both `hfeatures` and `hmaps` in the final proof concern the full ball of radius `c.tube_data.tube.radius`. The coefficient smoothness fields and `coefficients_exact` used at lines 102–103 are the corresponding fields of that same original packet. `background_mem` sends the literal whole-background range into the original coefficient domain.

The new background lemma supplies the genuine missing up-to-edge statement rather than assuming it for the unknown solution:

* `middleBackground_smooth` (Background, lines 31–51) differentiates the known translated middle feature within `closedStrip`, using its existing closed-strip smoothness and `uniqueDiffOn_closedStrip`. The transverse clipping agrees with the identity throughout the closed strip, including both endpoints of `Icc 0 1`; the longitudinal clip is globally smooth and preserves the transverse coordinate.
* `wholeBackground_smooth` (lines 56–79) combines the translated known left/right backgrounds, the known middle background, and smooth scalar exterior weights. Translation is only in the longitudinal coordinate, hence preserves both actual strip edges.
* `retainedBackground_smooth` (lines 81–97) uses the retained components' literal background-jet identities and the smoothness of the already given original strips. The underlying `contDiffOn_trineSpatialJetBackground` derives smoothness from those same literal known jets; `contDiffOn_trineSpatialResidualFeatureMap` reads the original strip and transport. Neither lemma asks for regularity of `c.correction`.

Composition with these known features yields the required coefficient smoothness on `closedStrip ×ˢ ball 0 S.radius`.

## Interior regularity

The canonical `weak_smooth_interior` (canonical source, lines 490–535) concludes smoothness rather than assuming it. It derives the principal square relation from `pairPrincipal_square`, which is the conjugation of the original `D.complexStructure` by the tube frame. Its weak input is the given completed weak equation on `complexClosedStrip`, restricted to the open interior. It then invokes the maintained weak CR interior regularity theorem for `p = 4` and smooth known coefficient functions.

Its physical-map conclusion is obtained by composing the resulting continuous-coordinate smoothness with `S.tube_smooth` and using `stripMap_eq_tube_fullBoundedValue` for the same `b`. Thus the interior representative is the actual tube map; no centred native-zero criterion is used.

## Both physical boundaries and actual geometry

`ambientGeometry D` (Geometry, lines 33–51) instantiates the canonical ambient-data record with the existing sphere-product inclusion/retraction, the original time-dependent `D.complexStructure`, and the original Hamiltonian vector field. I checked the underlying formulas in `TrineSpatialResidualDomain.lean:53–72` and `TrineSpatialResidualCoefficients.lean:45–95`. The ambient complex and Hamiltonian fields agree with their actual native values on the embedded sphere product; they are not replacement round or centre fields.

`boundaryEmbedding side` is the actual `trineArcBrane side` inclusion. `TrineArcLabels.lean:33–56` identifies its carriers/atlases with the original trine/equator supports. The Lagrangian proof comes from the original native brane theorem (`TrineHeightStationaryPlanes.lean:42–44`); the half-dimension and support equality are discharged explicitly. These are geometric data of the fixed target and branes, independent of the unknown state.

`correction_support` (Correction, lines 54–64) proves support on each entire original physical brane for every longitudinal `s`. It uses the original positive weight only to invoke the completed moving-plane trace theorem with `hδ.le`, then combines the same packet's `traces`, its original-radius ball bound, and the literal map/tube identity. This is a derivation from completed trace membership, not a supplied nonlinear boundary condition.

The canonical `weak_physical_smooth_at_boundary` (lines 543–628) is side-parameterized. It constructs an adapted chart at the actual boundary value using the original tame complex structure, the Lagrangian embedding and half dimension. It transports the actual weak equation through the tube into that target chart (`weak_boundaryChart`, lines 339–420). That transport uses exact physical pair coefficients on the original radius; it does not assume coordinate or physical smoothness of the unknown map. The chart trace is real by the already derived brane support. The standard boundary principal form is derived from the adapted chart at the true boundary time. Smooth chart coefficients follow from the known ambient geometry. The half-plane weak CR bootstrap gives smoothness, which is transferred through the same chart inverse and the explicit side-dependent source change of variables.

`physical_weak_bootstrap` applies this result to both `false` and `true` and partitions an arbitrary `t ∈ Icc 0 1` into `t = 0`, `t = 1`, or `0 < t < 1` (Physical, lines 63–85). Consequently its conclusion is `ContMDiffOn ... ∞ ... closedStrip`, including both literal strip edges, rather than only interior smoothness or an unproved upper-edge reflection claim.

No `PhysicalReadout` record is needed for this action: that record belongs to the later coordinate/raw-jet/core/PDE conclusions of `completedWeakZero_regular`. The reviewed consumer calls the physical regularity lemmas directly and concludes precisely physical smoothness. I found no missing readout obligation for that conclusion.

## Scope and gaps

No source-level mathematical or full-contract gap was found for the complete active smooth-physical-correction statement. A search of the four additions and the canonical regularity source found no `sorry`, `admit`, `sorryAx`, axiom declaration, or unsafe proof bypass in their proof code. This textual check is not a recursive elaborated-environment axiom audit.

The original pre-atomic `glued-solution` record bundled smooth finite-energy native recovery, parameter dependence, quotient uniqueness, convergence, coverage, collars and further geometry. This source proves the whole current atomic physical-smoothness action, not that entire historical bundle. It does not by itself establish finite original strip-density energy, a `Strip` constructor, coordinate edge smoothness/raw-jet/core membership, native derivative/index identification, neck-parameter dependence, quotient uniqueness or collars. Those are separate conclusions. Physical closed-strip smoothness also does not assert smoothness at the two compactified longitudinal infinities; that is not part of this active statement.

## Kernel status

**Not established by this report.** Per the read-only review assignment, I ran no Lean/lake build, changed no source or cache, inspected no compiled theorem type, and produced no kernel or recursive-axiom audit receipt. In particular the final correction source at hash `a8838868…` must receive exact-source strict compilation and the coordinated audit before the node can receive formalized proof credit. Existing producer claims or sibling build receipts do not substitute for that step.

The source-review PASS above is independent of, and must remain distinct from, that kernel-verification decision.
