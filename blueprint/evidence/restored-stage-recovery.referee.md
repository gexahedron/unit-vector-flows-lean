# Source-math full-contract referee: original restored stage recovery

Verdict: **PASS**. Review kind: `source-math-full-contract`.

The exact four-source packet proves universal same-map smoothness, the original pointwise physical equation and integrability of the original stripDensity for every regional zero of every supplied original retained-family member. No contract mismatch was found. The generic B smoothness/energy APIs display the positive-weight and same-auxiliary-axis Hamiltonian hypotheses; the final arbitrary-W wrappers derive both from the original retained data. No existence of a retained family or correction zero is claimed.

This is independent source-level mathematical and full-contract review only. The supplied strict PASS receipts and combined audit PASS (71 declarations, 59 private, 8 APIs, four owners, Std3) were context; this report does not independently certify compilation, the kernel, audit completeness or artifact provenance. No compiler, Git, canonical source edit, blueprint edit or blueprint build was performed. The prior smoothness referee report and verdict in `stage_smooth_recovery/` are preserved unchanged. An additional independent read-only helper check of the energy argument also returned PASS; the conclusions below were checked against the source itself.

## Exact four-source map

| Source | SHA256 |
| --- | --- |
| `JainFirst/Pairwise/NativeRestoredStageGeometry.lean` | `7883d1f459560a7bfcd79a4b4de5ed9fbe5c182f077e904e61f37d90f844f739` |
| `JainFirst/Pairwise/NativeRestoredStageRecovery.lean` | `74047601431d557a81c1d6f1d9c1403048fe6a0565b4fb1dad4dc4c2923c140c` |
| `JainFirst/Pairwise/NativeRestoredStageEquation.lean` | `f8ce9754cd913a60d23a6b4bb42de058e551deb725cbe982837b5a20f2526f57` |
| `JainFirst/Pairwise/NativeRestoredStageEnergy.lean` | `5cf259315e8892a110fe7a9c1477a70bb36c736a473ce362f66b7ae66083bbc5` |

All four SHA256s were computed from the current source bytes and match the requested map. The eight public APIs in namespace `JainFirst.Pairwise.NativeRestoredStage` are `background_smooth`, `trace`, `restoredPreglue_zero_smooth`, `retainedFrames_zero_smooth`, `restoredPreglue_zero_physical_equation`, `retainedFrames_zero_physical_equation`, `restoredPreglue_zero_finiteEnergy` and `retainedFrames_zero_finiteEnergy`.

## Milestone checks

The current `strip-gluing--stage-smooth-recovery` node asks for a smooth representative equal to the literal restored-offset map and depends on `strip-gluing--stage-completed-correction`. The reviewed conclusion proves that literal map itself smooth, so there is no representative-equality gap.

The current `strip-gluing--stage-physical-equation` node asks for the original Hamiltonian-perturbed Cauchy–Riemann equation on the open strip, retaining P(s), δ, generally nonzero physical offset, full ends, moving planes and literal map. Its dependencies are completed correction and smooth recovery. Equation 63-81 proves precisely the original `stripResidual (P.data stage)` is zero at every open-strip point for the same map.

The current `strip-gluing--stage-finite-energy` node asks for finite original stripDensity energy, with no supplied unknown-energy certificate. Its dependencies are smooth recovery and completed correction. Energy 176-202 concludes literally `IntegrableOn (stripDensity (P.data stage) (B.nativeChart.map b)) Floer.openStrip`, and the same expression for the supplied W member. It does not conclude merely finite coordinate norm, a surrogate energy, or reference energy.

All three target records were Open when inspected. The separately Open `strip-gluing--stage-completed-correction` record constructs a zero of the original restored equation, with its common eventual threshold and retained correction family; its Newton/inverse/error/construction obligations remain separate. This report grants source-math acceptance to the conditional universal recovery implications only. It does not change any node status or assert existence of W, a zero, or a coherent chosen family.

## Same original witnesses, scope and premises

The original `RestoredPreglue` record (`OrdinaryStagePreglueEquation.lean:84-99`) retains its exact original construction, centre map, auxiliary axes, transport, coefficient section for `(P.data stage)` and δ, and actual weighted centre residual `offset_ae`. Its chart is exactly `coefficientSection.chart input output B.offset` (109-111). The chart uses the literal tube's region, planes, map, frame and core (`OrdinaryStagePreglueSection.lean:272-280`). Its full chord paths remain the original output and input paths for every state and every chord parameter (`OrdinaryStagePreglueEquation.lean:117-127`); no end-path restriction is introduced by this packet.

Each W API quantifies over arbitrary original `RetainedFrames G φ hw u v`, every R allowed by the original `W.frames.start ≤ R`, and every b in the entire original `(W.restored R hR).nativeChart.region` with its exact sectionMap zero. The same b, B, map, datum, chord triple, neck, frame, weight and offset occur in the conclusions. No new family or zero is selected, no later threshold is imposed, and no small source ball replaces the region.

For smoothness and energy the W wrappers derive hH by rewriting with `(W.restored_framed R hR).1` and applying `W.hamiltonian_eq` (Recovery 207-211; Energy 198-202). These are original RetainedFrames fields; `UniformlyFramed` starts with exactly `B.auxiliaryAxes = W.axes`. The original positive δ is `hw.1`, not a new selected weight. Equation needs no additional hH because the exact physical coefficient identities already belong to B's coefficient section. No public final wrapper asks for unknown smoothness, core membership, finite energy or native Strip membership.

The stage is arbitrary `Finset E` throughout. There is no nonempty-stage, proper-stage, `HeightStage`, final-disjointness or nonempty-graph restriction. The original construction has base and height constructors with a common physical conclusion (`OrdinaryStagePreglueEquation.lean:55-79`); all subsequent arguments use that same conclusion. Thus the implication covers base, intermediate and full stages wherever their original data are supplied, without manufacturing inhabitants of empty chord carriers.

## Smoothness check, reaffirmed

Geometry 40-54 derives smoothness of the retained first-jet background from the same smooth geometric preglue core and its original transport. That centre is already smooth by the original construction; no smoothness of the unknown b is used. It extends the existing SelectedStageZero geometry from `ofStrip` to an arbitrary compatible core, and differentiates the actual feature map on the unique-differentiable closed strip.

Geometry 58-76 preserves the original two physical branes using `compactTube_eq` and the literal moving plane. Recovery 60-73 obtains actual moving-plane traces at every regional completed state using the closure-based `value_mem_movingPlane_of_region`, without asserting core membership. Recovery 75-90 obtains weak CR from the actual `B.offset` and `offset_ae`, rather than the centred zero criterion.

Recovery 117-151 uses coefficient smoothness and exact identities on the entire original ball and derives the required norm bound from regional membership. The canonical interior bootstrap is applied with `r := B.coefficientSection.tube.radius` and `hrS := le_rfl`. Both boundary branches (152-179) use that same full radius, same map, same weak equation, and true embedded Lagrangian stage branes. The ambient geometry preserves `(P.data stage).complexStructure`, including arbitrary time dependence, and its true Hamiltonian field through the same hH. Recovery 180-193 covers every t = 0, t = 1 and 0 < t < 1 on the whole closed strip. No radius or weight change occurs.

## Original physical equation check

`interior_recovery` (Equation 45-59) supplies the retained background's proved smoothness to `spatialOffsetSection_zero_actual_equation`, together with exactly B.offset, B.offset_ae, the same smooth coefficient maps/domain and `coefficientSection.coefficients`. It concludes true open-strip coordinate smoothness, physical map smoothness and the pointwise original residual equation for the same b. Coordinate smoothness is proved; it is not inferred from physical smoothness through an unproved inverse or supplied as a premise.

The imported actual-equation theorem (`SpatialSpliceInteriorRealization.lean:187-232`) uses the full original tube ball and exact coefficient identities with `pairPrincipalInFrame` and `pairZerothResidualInFrame`. At the regional state the true principal operator squares to -1. The original-offset weak equation bootstraps the same coordinate reader (53-98), and its true weak derivative agrees almost everywhere with the classical derivative (104-136). Continuity then gives the coordinate equation at every interior point.

The physical chain-rule identity (141-182) holds for a differentiable regional state without a core assumption: local equality with the literal tube gives the actual derivative of the same physical map. Applying the unchanged invertible frame converts the coordinate equation to `stripResidual (P.data stage) = 0`. This is the required completion-to-physical readout; it does not misuse the dense-core-only SectionRealized identity. The generally nonzero centre offset remains restored throughout. The final API (63-68) extracts the pointwise equation, and its W wrapper (72-81) applies it to the same original member with `hw.1`.

## Original finite-energy check

Energy 62-94 proves longitudinal L² of the actual centre rather than assuming it. The original `FullPhysicalPreglue` gives the literal exterior equalities with u shifted by R and v shifted by -R. `Strip.longitudinalShift` preserves their same original data, full chords, true equation and native finite energy (`StripLongitudinalShift.lean:57-119`). `sphereProduct_strip_longitudinal_memLp_two` uses the known native strips' original energy and true time-dependent datum to control their literal ambient longitudinal derivatives (`SphereProductStripLongitudinalL2.lean:69-101`). These are known input-strip energies, not an unknown-correction energy premise.

`memLp_longitudinal_of_exterior_comparison` (`NativeRestoredTrineEnergyBasics.lean:137-192`) then proves centre L² from exactly those two exterior comparisons. It uses local derivative agreement outside the neck and bounds the original smooth centre derivative on the compact rectangle [-2,2] × [0,1]. Its indicator majorant has finite measure. There is no constant integrated across the entire infinite strip and no late-neck assertion.

Energy 135-147 uses the actual open coordinate smoothness proved by `interior_recovery`. `completed_open_value_and_velocity_memLp_two` (EnergyBasics 59-78) gives L² of the same unweighted coordinate ξ and its true classical longitudinal derivative from the original positive-weight W1,4 raw jet. It uses weak/classical derivative equality on the open strip; neither boundary coordinate smoothness nor a supplied energy/core property is required. The weight remains the original δ.

The finite readout is exactly the original `mixedStageCompatibleCoreSpatialAmbient` Λ, feature map χ and ξ from B. Energy 113-127 proves literal ambient equality using the same tube and `compactTube_eq`. The true feature range is compact because the original finite-dimensional features are continuous on the compact square (143-146). Their longitudinal velocity is bounded by the actual retained background norm via its original first-derivative slot (96-111). No uniform-in-R assumption beyond the actual retained data is inserted.

Energy 148-157 identifies the zero-coordinate readout with the same original centre map locally in the open strip, hence its true derivative has the centre L² just proved. Energy 158-165 applies the genuine reference-subtracted estimate. Its underlying identity (`NativePairedCompletedZeroEnergyReadout.lean:49-70`) subtracts DΛ(χ,0) before estimating the horizontal term. Compact feature range and the actual finite coordinate bound control DΛ and its difference. The resulting bound is centre velocity plus C·B·|ξ| plus C·|ξ_s| (119-167); the bounded background velocity multiplies the displacement. Thus the argument needs no L² of χ_s and introduces no nonintegrable constant. The helper (171-204) then supplies L² of the actual readout derivative. Energy 166-172 transfers it to the literal physical map using local ambient readback, retaining exactly the same χ/Λ/ξ and b. Its auxiliary estimate ball is the finite bound of this actual ξ under a globally smooth readout, not a restriction or shrink of the native chart radius.

Finally Energy 182-185 combines the same map's proved whole-closed-strip smoothness, its original pointwise equation and actual ambient longitudinal L². `sphereProduct_stripFiniteEnergy_of_longitudinal_memLp` (`SphereProductStripFiniteEnergy.lean:23-38`) bounds the literal original density by a constant times that same longitudinal norm squared and proves measurability, giving precisely the required integrability. No surrogate norm or unknown native strip replaces this map. The final W wrapper derives original hH and positivity from W/hw and retains every original regional state.

## Accepted scope and remaining work

PASS applies to all eight listed APIs at the exact four source hashes. Every supplied original W/R member and every regional zero of its same arbitrary-offset chart has its literal physical map smooth on the whole closed strip, satisfies the original equation on the whole open strip and has integrable original stripDensity there, with full original ends, weight, stage, moving planes, frames and tube retained. No smaller-radius or later-neck premise is used.

This packet establishes no zero or retained-frame existence, no chosen/coherent correction family, no neck-parameter dependence, quotient uniqueness, collar/coverage result or class/index transport. The separately Open correction-construction action remains necessary. This review itself adds no kernel/audit/provenance or blueprint certification.
