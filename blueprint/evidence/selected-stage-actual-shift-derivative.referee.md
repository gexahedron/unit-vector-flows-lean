# Independent source-math full-contract referee: retained selected shift derivative

Verdict: **PASS**. Review kind: `source-math-full-contract`.

The three exact sources prove the existing action `mixed-regularity--selected-shift-derivative`: the already retained, globally named `selectedShiftLift G φ P hw hs u` has Banach derivative at zero equal to the already retained `selectedOrbit G φ P hw hs u`, in the unchanged `StripW1p δ (selectedSection G φ P hw hs u).planes 4`. No additional final premise or source-contract mismatch was found.

This is an independent mathematical and full-contract source review. It does not certify compilation, kernel acceptance, exhaustive axiom/origin auditing, receipt freshness, artifact lineage, or blueprint publication. No compiler, Git command, blueprint build, canonical source edit, or blueprint edit was performed. Only this report and its structured verdict were written.

## Exact source and API bindings

The current source bytes were hashed independently and agree with `required-heads.json` and the requested map.

| Source | SHA256 | Required public theorem |
| --- | --- | --- |
| `JainFirst/Pairwise/NativeSelectedStageShiftRecoveryVelocity.lean` | `1efd104d57f2d767a6aa582ae8b51704965a7e5b5e1a1d8fc69c42e620977dfc` | `JainFirst.Pairwise.NativeSelectedStageShift.mixedStageRecovery_velocity_eq_frame` |
| `JainFirst/Pairwise/NativeSelectedStageRawShiftDerivative.lean` | `0f7b5e11093ac3114edb2746f7b1d7cbf851504921ac6c297711a00c17508e02` | `JainFirst.Pairwise.NativeSelectedStageShift.exists_mixedStagePhysicalShiftDerivative` |
| `JainFirst/Pairwise/NativeSelectedStageActualShiftDerivative.lean` | `27328feb76bd83d267b7d8415a91bf40ee1f0637a387ebbab340090895822e92` | `JainFirst.Pairwise.NativeSelectedStageShift.selectedShiftLift_hasDerivAt` |

The existing blueprint statement asks for the derivative of the retained `fᵤ`, equal to the same represented `orbitᵤ` in the unchanged domain of `Cᵤ`. Its assumptions retain the original family, positive weight, full chords and branes, selected section/frame/tube/moving planes, orbit and lift. Its three inputs are actual-shift-lift, represented-translation-jet and selected-end-jets. The final theorem (Actual 113–127) has precisely the original contextual parameters `G`, `φ`, `P`, `hw : StageWeight G φ P δ`, `hs : s ≠ ∅`, full original chord pair `i/o`, and actual original strip `u`. It adds no differentiability, represented-orbit, inverse-derivative, coordinate-recovery, weighted-smallness, nonstationarity, or Hamiltonian premise.

## Same retained witnesses and local scope

Actual 120–125 obtains end jets from `memberEndJets_of_stageWeight`, takes `selectedShiftLift_spec` and `selectedShiftLift_eventually` for the same named function, and passes exactly `selectedSection G φ P hw hs u` to the support theorem. It does not invoke an existence theorem to choose another lift. The existing lift module's eventual statement comes from its one named `selectedShiftRadius`; the new proof neither redefines that radius nor changes any of its representation or endpoint assertions.

The proof intersects the retained representation neighbourhood with a finite-recovery neighbourhood and chooses an auxiliary positive parameter radius (Raw 133–146). This is a local proof neighbourhood for differentiating the same global function at zero. It is not a new curve, replacement selected radius, new tube radius, changed weight, or window-dependent lift. No differentiability on the entire retained interval is claimed.

The final result covers every supplied original strip of every nonempty stage to which the retained section applies, including stationary strips. It asserts no base-stage result. There is no nonempty chord-carrier assumption beyond the actual supplied `i`, `o`, and `u`, and no manufactured inhabitants of empty carriers.

## Actual finite inverse and physical velocity

The velocity support theorem is about the literal canonical mixed-stage compact tube. Its hypotheses bind `S.compactTube` to the tube built from the same compatible core and transport, and bind the represented state by `S.map b = v.map` (Velocity 51–68). It does not assume the derivative identity being proved.

At a fixed interior point, Velocity 69–103 uses regional membership to put the actual displacement in the original open tube ball. The recovery property and injectivity of that same tube show that the recovered ambient-coordinate inverse is a local left inverse of the actual finite readout. Differentiating this local identity gives `Dq ∘ Df = id` (104–115).

Velocity 116–134 then identifies the actual readout's vertical derivative with the sphere-product inclusion derivative composed with the inverse tube frame. The represented map identity and `S.frame_eq_tubeFrame` identify the vector as the genuine manifold longitudinal derivative of the original physical map, read in the frame at the same state `b`. Applying the differentiated left-inverse identity gives the exact stated inverse-coordinate velocity (135–137). In particular, neither a surrogate coordinate inverse nor a supplied frame/velocity equality replaces the geometric argument.

The final attachment constructs all finite-recovery premises from `CompletedPhysicalSection` itself (Actual 71–104): `exists_mixedStageCompatibleCoreSpatialRecovery` is applied to `C.frame` at `C.tube.radius_pos`, and the actual `C.compactTube_eq`, `C.background`, and `C.background_eq` are supplied. Uniform ambient nearness of the actual physical shifts follows from continuity of their compactified native maps, postcomposition by the inclusion, and the compact-domain supremum estimate (74–95). It is proved, not added as a final hypothesis.

## Full original chords and nonzero Hamiltonian

Raw 81–86 uses ambient jets toward the literal original parametrized chord paths, with `chordParameter z.2`. The datum remains the original arbitrary `A`; the final application uses `A = P.data s`. There is no zero-Hamiltonian or constant-end restriction in these theorem signatures or in the final attachment.

Raw 110–125 applies `exists_strip_longitudinal_bounds_of_chordJets` directly to those time-parametrized chord profiles. The support theorem cancels a profile depending only on strip time when taking the longitudinal derivative, and controls its first spatial jet through the first and second jets of the difference from the original profile. It does not replace a nonconstant chord by a constant point. Compact-neck estimates supply global bounds for the remaining spatial derivatives.

Actual 120 derives the pairwise common rate strictly exceeding the same original `δ` from `memberEndJets_of_stageWeight`; `hEnd u` supplies the original strip's jets. Positivity/nonnegativity comes from the same `hw`. Constants and local neighbourhoods may depend on the supplied strip; no uniformity over all strips or smaller weight is asserted. The physical shift is literally `stripMap u.map (z + (r, 0))`, so the derivative has the positive longitudinal-translation sign.

## All raw slots and the Banach derivative

Raw 126–146 bounds the derivatives of the actual feature map using the original retained first-jet background, and keeps the inverse readout arguments in a compact subset of its smooth domain. `exists_stripRecovery_velocityJet_bound` then gives a uniform bound, at the same exponential rate, for the full unweighted first jet of the parameter velocity. Spatial derivatives of the inverse and the moving geometry are included in this bound; they are not discarded.

Raw 153–184 identifies the actual completed coordinate value of the same `f r` with the smooth recovered displacement on the whole closed strip. Tube injectivity is used with the same regional state and exact physical shift representation. `fullBoundedValue_rawJet_of_contDiffOn` derives equality of the original raw completed slots with the weighted classical jet; no represented-orbit or raw-jet identity is assumed for `f`.

Raw 185–193 differentiates all three unweighted slots, using joint smoothness and `hasDerivAt_stripJet_zero_parameter`, then applies `exists_hasDerivAt_of_uniform_exp_stripJet_derivative` in the original moving-plane completion. The latter theorem uses the scalar mean-value bound and dominated convergence: multiplication by the original growing weight leaves the integrable majorant proportional to `exp (-(rate - δ) |s|)`, with `rate > δ` and finite exponent `4`. Difference quotients lie in the same closed `StripW1p` carrier, so their limit belongs to that carrier. The conclusion is a Banach derivative in the exact original weighted space, not merely a pointwise physical derivative.

Raw 195–215 applies the actual inverse-velocity theorem at `f 0` and identifies the velocity with the same physical longitudinal vector on the open strip. Local equality there identifies its spatial derivatives as well, so the complete raw weighted jet, including both derivative slots, is the one claimed. Actual 105–107 uses the already proved `f 0 = 0` to obtain the retained centre tube frame. Finally `selectedOrbit_unique` identifies the constructed derivative element with the previously retained `selectedOrbit` (Actual 126–127); no new vector is retained or supplied as a premise.

## Findings and limits

No mathematical or full-contract finding blocks acceptance of the three listed APIs at the exact hashes above. The packet closes the named derivative-at-zero action for the one retained lift and orbit.

It does not prove a smooth local action on all completed zeros, higher parameter derivatives, differentiability at every shift, an extension to the empty stage, quotient/slice assertions, or any new correction/native-strip existence. It does not change the retained weight, section, frame, tube, original moving planes, full end paths, lift, orbit, or selected radius. Kernel/audit/provenance checks and all blueprint acceptance or publication remain separate.
