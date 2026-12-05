# Geometric and analytic progress for the manuscript proof

This contribution proves the actual first-disc geometry, integral class conservation and source coefficient identity for concentrating ordinary index-two sequences; assembles proper-stage low-dimensional energy and class conservation; proves the two cylindrical factor Maslov–area calibrations and both physical area-period contracts; and constructs the retained base splice inverse subject to the exact two exterior surjectivity obligations. The constructions preserve the original perturbations, boundary labels, determinant conventions, selected weights and retained witnesses.

The verified contribution comprises **56 Lean sources checked with warnings treated as errors: 49 implementation owners and seven exhaustive audits**. Their audits cover **596 originating declarations**, including all generated declarations and **255 private declarations**, and require **165 public heads**. All packets have passed independent review.

## 1. The actual first disc and its source class

Fix a nonempty stage of the original `OrdinaryStageFamily`, its retained `StageWeight` and `RetainedRegular` evidence, and an index-two strip sequence with its actual selected profile family. If that family concentrates, [`ordinaryStage_indexTwo_selected_firstDisc`](../../JainFirst/Pairwise/NativeSelectedStageFirstDisc.lean) proves that there is one stationary principal, the original endpoint chords agree, and the original source energy is exactly $2\pi$. It then extracts a physical first-bubble witness from those normalized sources. The $4\pi$ lower bound for a nonconstant sphere excludes the sphere branch. The retained component is a nonconstant disc of area $2\pi$ and native determinant Maslov index two.

The extraction retains its actual subsequence, boundary side, convergent physical centres, positive scales tending to zero, rescaled convergence and energy footprints. [`criticalBoundaryProfile_of_selected`](../../JainFirst/Pairwise/NativeSelectedStageFirstDiscSource.lean) packages the same selection, with explicit identities for the original subsequence, longitudinal shifts and principal map. The stationary principal is the original Hamiltonian chord and may depend on the transverse time variable.

Three previously separate geometric premises are now constructed for that same witness:

- [`physicalFirstBubble_compact_body`](../../JainFirst/Pairwise/NativeSelectedStageDiscBodyWitness.lean) proves uniform convergence away from the attaching point on the **whole compactified square**, including both complete Hamiltonian ends. Full-area exhaustion controls the entire exterior; the proof does not extrapolate a finite-window estimate to the tails.
- [`physicalFirstDisc_marked_node` and `physicalFirstDisc_attachment`](../../JainFirst/Pairwise/NativeSelectedStageFirstDiscNeckMain.lean) identify the disc’s marked value with the retained principal at the actual boundary point.
- [`physicalFirstDisc_neckControl`](../../JainFirst/Pairwise/NativeSelectedStageFirstDiscNeckMain.lean) derives the actual rectangular neck estimate. The supporting proofs establish physical mass, derivative, shell and first-exit control, then recover the original boundary values through the actual Hamiltonian flow. The upper boundary uses the genuine inverse-flow stage brane.

These are applied to the existing physical excision theorems, with actual stage neighbourhood retracts. [`physicalFirstDisc_source_class_split`](../../JainFirst/Pairwise/NativeSelectedStageDiscConservation.lean) establishes integral labelled class conservation. The principal’s class is zero, so eventually

$$
 [u_{\sigma(w.sub(n))}]=\iota_b[d].
$$

Here both the further subsequence `w.sub` and the lower/upper label are those of the extracted witness. Translation invariance returns the equality to the original source strips, including their full endpoint paths. Applying the existing `stageStripExponent` and `stageStripWeight` gives equality of the original coefficient with the disc coefficient; no replacement character is introduced.

The combined endpoint is [`ordinaryStage_indexTwo_selected_disc_conservation`](../../JainFirst/Pairwise/NativeSelectedStageDiscConservationSelection.lean). It assumes the original selected profile family and its concentration, and constructs the disc, body, node, neck, class and coefficient conclusions. None of those conclusions is supplied as a new hypothesis.

These proofs complete the five proper-stage disc obligations: `capped-weights--proper-stage-disc-profile`, `capped-weights--proper-stage-body`, `capped-weights--proper-stage-node`, `capped-weights--proper-stage-neck` and `capped-weights--proper-stage-controls`.

## 2. Four cylindrical factor premises are discharged

[`NativeCylindricalFactorContracts`](../../JainFirst/Pairwise/NativeCylindricalFactorContracts.lean) verifies literal compatibility with the existing energy and bubble-mass interfaces:

| Proven declaration | Exact existing contract and original brane |
| --- | --- |
| `movedLower_existingFactorMaslovArea` | `LowerFactorMaslovArea` for `movedLowerEmbedding G φ edge P` |
| `remaining_existingFactorMaslovArea` | `RestFactorMaslovArea` for `remainingEmbedding edge s` |
| `movedLower_existingFactorEvenPeriods` | `FactorEvenPeriods` for the moved lower factor |
| `remaining_existingFactorEvenPeriods` | `FactorEvenPeriods` for the remaining factor |

For the lower factor, the original trine product has integral first homology killed by two. Twice every relative class therefore lifts to an ambient class. Actual relative integration and squared tangent-determinant winding agree on ambient classes through the existing native calibration; cancellation of two proves the full relative Maslov–area identity. The proof transports this identity through the original Hamiltonian-moved vertex embedding and the selected-edge coordinate diffeomorphism, using its genuine complex derivative and actual determinant maps. See [`movedLower_factorMaslovArea`](../../JainFirst/Pairwise/NativeCylindricalFactorLower.lean).

The remaining-factor argument inserts a fixed antipodal selected-edge pair into the **original full graph stage** `insert edge s`. Its area pullback is the original remaining sphere-product form; its actual tangent plane splits into the fixed selected antidiagonal plane and the untouched tangent plane. The determinant restriction proves the corresponding winding equality. [`remaining_factorMaslovArea`](../../JainFirst/Pairwise/NativeCylindricalFactorRemaining.lean) then uses the original graph’s full-stage calibration. No cubic graph on the deleted edge set is fabricated.

Both period theorems concern the original smooth-disc source integral. The lower proof obtains $2\pi\mathbb Z$ periods from the doubled ambient lift. The remaining character is explicitly twice the sum of the original full-stage degrees of the slice class. [`factor_disc_area_eq`](../../JainFirst/Pairwise/NativeCylindricalFactorDiscArea.lean) connects physical disc integration with the full integral relative class. These period characters satisfy the mass interface; the separate Maslov theorems retain the genuine determinant winding.

## 3. The retained base inverse at the initial weight

[`selectedWeightOrder_with_originalPacket_baseModels`](../../JainFirst/Pairwise/NativeBaseStageRetainedInverseSelection.lean) chooses a common normalized-model inverse cap **before** the original local selection. One selected datum and weight retain the entire `OriginalLocalPacket`, all-member `StageWeight` conclusions, native base admissibility and the realized native regularity charts. The selected weight is not subsequently replaced.

The new base analysis supplies actual normalized end tails, directional Fredholmness and directional inverses. [`isFredholm_baseSection`](../../JainFirst/Pairwise/NativeBaseStageRetainedExteriorInverseFredholm.lean) also proves Fredholmness, hence closed range, for the literal growing-weight completed physical linearization.

For fixed retained frames `W` and their actual `ExteriorModels W`, [`exists_baseRetainedRightInverse_of_exteriorOnto`](../../JainFirst/Pairwise/NativeBaseStageRetainedInverse.lean) constructs the neck inverse, both directional inverses and all three patch comparisons. From surjectivity of `Mo.left.linearization` and `Mo.right.linearization`, it obtains one $M>0$ such that the original restored splice operator has a right inverse of norm at most $M$ for every sufficiently long neck.

**The exact remaining obstruction is exterior surjectivity.** Existing base regularity produces an onto derivative in a realized native chart. The target here is the supplied `CompletedPhysicalSection` in its certified exterior frame. Transferring onto-ness still requires the actual compact-core frame transport and differential intertwining, including the original nonzero Hamiltonian term, together with the bounded onto target gauge. Closed range is now proved. The available zero-Hamiltonian cylindrical conjugacy bridge does not itself establish this different ordinary-stage attachment.

## 4. Verified proper-stage energy and class conservation

[`ordinaryStage_lowDim_selected_conservation`](../../JainFirst/Pairwise/NativeSelectedStageLowDimConservation.lean) constructs one common final selection for every supplied actual `OrderedLevelsAlong` family at a nonempty stage. Its hypotheses retain the original `P`, `StageWeight`, `RetainedRegular`, full endpoint chords, and selected-section index one or two. Energy or integral-class conservation is not assumed.

In the nonconcentrating case, the final restriction is `τ = id`: the entire supplied subsequence is retained. In the concentrating case, the index is two and `τ = w.sub` for the same physical first-disc witness, with `C.subsequence = σ`. Both cases retain precisely the supplied principal profiles and centres, restricted by `τ`, with their full equation and all chart-jet convergence.

[`ordinaryStage_lowDim_selected_energy`](../../JainFirst/Pairwise/NativeSelectedStageLowDimConservationSelection.lean) proves that **every original source energy** equals the sum of the unchanged principal energies and the optional disc’s actual area, as well as convergence along `σ ∘ τ` to that sum. [`ordinaryStage_lowDim_selected_class`](../../JainFirst/Pairwise/NativeSelectedStageLowDimConservation.lean) proves eventual equality of the original integral labelled source class with the sum of the principal classes and that same labelled disc class. The common endpoint supplies both identities on one selection. These are universal consumers of supplied actual ordered profiles; no additional compiled wrapper constructing the initial ordered selection is included.

The broader `energy-equality` and `class-stabilization` actions also cover the original base datum `P.data ∅`. Their statements remain unchanged and both statuses remain **Open** because base selected-limit accounting has not been supplied elsewhere. The verified proper-stage results are additional evidence for those broader actions. The five first-disc promotions above have their own completed scope.

## 5. Verification, manuscript correspondence and remaining scope

All seven audits enumerate declarations by actual implementation-module ownership, including private and generated declarations; check required public exports and declaration kinds; and recursively reject axioms beyond `propext`, `Classical.choice` and `Quot.sound`. The verified accounting is:

| Packet | Implementation owners | Originating declarations | Private declarations | Required heads |
| --- | ---: | ---: | ---: | ---: |
| First-disc geometry | 17 | 172 | 53 | 58 |
| Body and disc conservation | 4 | 41 | 29 | 9 |
| Retained base inverse | 6 | 27 | 2 | 9 |
| Lower factor | 11 | 196 | 112 | 41 |
| Remaining factor | 6 | 109 | 59 | 28 |
| Existing factor contracts | 1 | 6 | 0 | 4 |
| Proper-stage low-dimensional conservation | 4 | 45 | 0 | 16 |

The new sources pass warnings-as-errors checks. Independent reviews verify the mathematics and exact current source, direct-import, configuration, five-artifact, log and compiler identities. Implementation and review work was split across agents in additive files, preserving the concurrent quotient, gluing and continuation lanes.

Publication also preserves the concurrent `843aa4c` extension of the observed native quotient to retained base sections. Its constructor uses a supplied exact completed height section at a nonstationary native centre, the original height-Hamiltonian identity, ambient end jets at a rate above the retained positive weight, and the exact derivative's Fredholmness and surjectivity. The separate base theorem transfers supplied final-frame rate witnesses to those jets. This is useful additional progress, but its inverse on nearby actual zero maps does not establish the exterior linear surjectivity still required by our retained base inverse. The earlier complete integration reviews remain bound to their preserved snapshot; the accompanying concurrent-integration review records this later source-only update explicitly.

The results match the [manuscript](../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex): its closed labelled area identity, minimal-disc degeneration, cylindrical factor comparison, and initial choice of a weight below common gaps. **No manuscript amendment is required by these checks.** Remaining formal attachment obligations are stated explicitly rather than treated as contradictions in the paper.

The latest [aligned-reference decision](cylindrical-retyping-decision.md) remains essential. Existing seed cylinder results do not supply a family over the selected end tuple. The member constructor must use the literal final frames of `Q.data p`, retain one family `F(p,s)(b)`, and prove common frozen neighbourhoods, joint Fredholm windows and compatible selection bounds before choosing the retained parameters. Cross/stationary regularity and continuation must then attach to that same member family. Our lower calibration quantifies over arbitrary original `StripData`, and the remaining calibration has no seed parameter, so these geometric results apply once those actual families are constructed.

The complete theorem still requires that member-family work, the base exterior derivative transfer, the base energy and integral-class accounting, and the remaining global compactification, gluing/coverage, disc-face-index and continuation attachments in their respective scopes. This contribution removes concrete geometric premises from that route; it does not assert completion of those independent analytical obligations.
