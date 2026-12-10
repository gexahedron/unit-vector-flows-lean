# Retained homotopy small energy — full-source checkpoint

Owned action: `continuation-homotopies--parameter-small-energy`; claim #231; draft PR #232.

This is a full-source checkpoint, not acceptance evidence. The active blueprint is unchanged. The final theorem `retained_homotopy_small_energy` is now written, and development compiler corrections are in progress. Fresh audited acceptance has not yet been obtained.

## Exact target

The relative direction pair c is fixed before the threshold and constant. The conclusion then quantifies over every T >= 0, every original native solution between complete chords of the same retained member, every point of the closed strip and every radius 0 < r <= 1/4. It uses the actual translatedData, lowerTrack, fixed upperBrane, original continuationDensity and original fixed ambient inclusion. The existing retained geometry constructs both closed Lagrangian embeddings, and translatedData_uniform_confinement supplies the common compact target.

## Proof

A compact real parameter is lifted as a constant holomorphic coordinate; it contributes zero area and zero derivative. Pointwise vertical tameness, openness and compactness construct one graph area coefficient. Compact tangent quadratic domination constructs a uniform comparison with the actual continuation density. A jointly smooth ambient extension of the actual gauge constructs a uniform derivative readback. The central theorem has local equation and boundary hypotheses so that it applies to exact translated readings without pretending that a local reading is a global one-way solution.

For T >= 1 the exact affine members b_first + alpha(T)c_first and b_second + alpha(T)c_second are retained. For 0 <= T <= 1 two fixed source patches suffice. Exact autonomous collars allow remaining source centres to be moved into the same bounded reference patches. A finite minimum of four thresholds and sum of four derivative constants supplies the all-neck estimate.

## Review and validation status

Independent mathematical source review approved the constant-coordinate construction, finite-cover taming argument, compact quadratic energy comparison, full within-closed-strip ambient derivative readback, exact source recentering and final retained-geometry instantiation. The final statement contains no supplied uniform chart, taming, gauge or confinement bound. This review is distinct from compiler acceptance.

The contribution manifest lists all 21 implementation roots and one exhaustive audit root. The audit checks exact originating modules, required public declaration names and kinds, full types, all generated/private declarations and recursive axioms, permitting only propext, Classical.choice and Quot.sound. It is not yet a passing audit receipt.

Development compilation uses the unchanged local_ci controller with source-qualified native Linux caches. Development checks have passed for TranslatedParameters, TranslatedSmoothFamily, TranslatedWindows, TranslatedReading, TranslatedTracks, TranslatedMeasure, TranslatedSourceReading, CompactFamilyStructure, CompactFamilyGradient, UniformTame, PhysicalFamily, GaugeFamily, RawGraph, FamilyEnergyReference and FamilyEnergy. These are development results, not the final fresh exhaustive acceptance receipt. FamilyReadback, FamilyCentral, TranslatedActualReadings, TranslatedFamilyApplication, TranslatedGradient, SelectedGradient and the exhaustive Audit remain pending at this source checkpoint. No action status promotion or merge is claimed at this checkpoint.

Latest main reviewed: 82ac107abaf37ef4eb8740863f12d5bd90cf1bfd (boundary-weight reduction, PR #239). The action remains Open with byte-equivalent JSON for its complete original contract and all three direct prerequisite nodes relative to the preceding review at 58abe02da7f225570adffc57046f083269e20a33. Complete Git tree identities confirm that JainFirst, .github, ci, tools, root Lean imports and the locked toolchain/lake configuration are unchanged between those two main revisions. The pruning did not remove or weaken this action.

## Paper conventions

Finite-neck affine parameters agree with the manuscript. Local source balls use the established repository metric on R x R, which is the max norm. Euclidean discs are obtained by using the inscribed max-norm ball of radius r/sqrt(2), positivity of the original density, and doubling the derivative constant when retaining the same target norm. A simultaneous change of target or derivative norm contributes an additional fixed finite-dimensional norm-equivalence factor. This elementary norm conversion is a proof-level explanation, not a separately compiled conversion theorem at this checkpoint.

## Offline recovery and hosted validation

The local execution host became unavailable before complete compiler and audit acceptance. Recovery commit `1df408cbf86de5b8f117208579005f549484dd6f` preserves the five pending source repairs and the independent mathematical review; all six recovered branch files were fetched again and checked against their intended contents.

Validation now resumes through the unchanged official repository workflow and contribution manifest. The matching main cache baseline is run `48480698927` at `bb695709`, with native ABI `46bc52e7df9951794fac271d46a5013a`; using that cache does not itself establish acceptance of these new sources. Implementation compilation, exhaustive audit, and original-action acceptance remain pending. The active blueprint is unchanged.

## Recovered local development checkpoint

The execution host is available again. This source checkpoint saves fourteen owner-confirmed stable repairs without modifying the running local compiler inputs. TranslatedActualReadings is deliberately excluded: its native datum binder is under diagnosis, and temporary diagnostic commands are not published. Its last published source remains present and no successful compilation of that module is asserted.

Official run [48502757394](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48502757394), at source head 82b25aa3bc051a617b3cc8125d38f602acda5af9, entered its runner at 08:33:17 UTC on 10 December 2026. Its action-specific plan succeeded, and the pinned main dependency-baseline step began at 08:34:46 UTC. The workflow qualifies the actual PR merge parents, preserves the existing planner and fresh-check gates, and uses an isolated cache lineage populated only by the independently verified main checkpoint. This progress commit skips a new CI run so that the ongoing dependency restoration can finish. It does not claim that the earlier source head passes, and it does not close the action.

The published native source snapshot is:

| Module | SHA-256 | Development status at snapshot |
| --- | --- | --- |
| CompactFamilyStructure | `4188a9fcc644df4c70e2c608bd05d3a3e6fc545efc4f3f9dceb8856c8814a1c4` | Passed with warnings treated as errors |
| CompactFamilyGradient | `84d60f087a2bd32f0a22196552e99d1a57a07f4c9cfbc8e05d5e9157db3808e3` | Passed with warnings treated as errors |
| FamilyEnergyReference | `cbe2905cabe0f2f441a0408cca08fad0715d5f9d1ede1874d4c6050db2feac3b` | Passed with warnings treated as errors |
| FamilyEnergy | `9edd5c1e2f0c94875165b6eb00c06a18eba2777edd49ed2c09848ceb5a59f765` | Passed with warnings treated as errors |
| PhysicalFamily | `b6a84f1af5b005043a2959ae421f2e686038ba9e33840c7e9eeb1502cd1321ee` | Passed with warnings treated as errors |
| GaugeFamily | `da1ba8aab85db86ed2cea959034759b943e25a8ca3a6bb52d530edb17cff60be` | Passed with warnings treated as errors |
| RawGraph | `63e2e8cd3ab610dd076261f1cfe0180dafff105e5ed5e84d0461e0e9025380c2` | Passed with warnings treated as errors |
| FamilyReadback | `78befd79843dd08d6d51e771efeb72e870134c19b64c3577c69ab49d26117b77` | Pending |
| FamilyCentral | `546b2aea58f3118a981453494c27fbf9f1ae2138c7f71c9f28191d0998d0bdbc` | Pending |
| SelectedGradient | `b8bc64db5c0b64d60cf99e36e5b51d4435a8190d11625f74bdadd9ae78db5798` | Pending |
| TranslatedMeasure | `11631ea6256d522e3c0b7f991c15976a3be3d4e993434d901b59b6ecf110d85c` | Passed with warnings treated as errors |
| TranslatedSourceReading | `ff96d30c83b4086c22bfe5a092fa460d5da800aa966df1eb31b991fb2756dc14` | Passed with warnings treated as errors |
| TranslatedFamilyApplication | `646106cca53f669d407b061653d97bad95b98a72f5debfafc29129e3b121a8c4` | Pending |
| TranslatedGradient | `da46a1f0c25f56ce74ca52cf0dfdfbeb2aea41da9f60c05b059557d0eb183603` | Pending |
