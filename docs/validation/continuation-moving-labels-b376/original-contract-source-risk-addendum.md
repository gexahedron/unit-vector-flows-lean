# Source-only K/H elaboration-risk addendum

Proof commit: `863f809080d7226119f55e3000227c1b39029333`.

**Result: no concrete post-fix type, instance or definitional-equality defect was found in this focused source inspection. No elaboration acceptance is granted.**

`OriginalContract.lean` is exactly 16,161 UTF-8 bytes, SHA256 `8b9248244b0c6eb111b0139de2d8b69837e560ea7779d0a8ced96509fd867b09`, Git blob `3675931777f32b50288cae519955234b8693a12d`. The proof source was not changed and no compiler was launched.

## Focused findings

- `HData` and `HView` supply the literal `selectedData hQ W Kfirst Ksecond bfirst bsecond T c`. The imported declaration takes those arguments, with both supplied families based on the same retained datum and buffered window and with opposite directions. The grouped `(HTrack T) q` is the intended application.
- `KView` supplies the literal `Kfirst.family.data c`. Neither view substitutes another family, neck, member or input/output path. Their bodies agree with the existing Paper wrappers, inspected as source references only.
- `coefficientView` copies the map, ordered ends, upper trace, equation and finite-energy proof. The K/H map, boundary, density and energy readbacks therefore have the required source-level reductions. For the autonomous endpoint, `ofStripData` reduces the Hamiltonian to its original time-dependent expression, and the two energy definitions use the resulting same density and map.
- The profile/K/H class consumers match `installedMovingCoefficientClass_readback` with the same labels, physical map and `false, true` orientation. Their lower-containment proofs agree after unfolding; proof irrelevance covers proof-term presentation differences.
- The upper closed-support step uses the imported properness theorem for the same upper embedding. The track-containment inputs are the exact supplied selected/relative profiles.

## Exact inspected source and declaration bindings

All paths below are repository-relative at the proof commit above. The table identifies the declarations inspected, not a full transitive-source or runtime audit. `Paper.lean` is a comparison reference and is not an import of `OriginalContract.lean`.

| Source | Git blob | Inspected declarations |
|---|---|---|
| `JainFirst/Unconditional/ContinuationMovingCoefficientLabels/OriginalContract.lean` | `3675931777f32b50288cae519955234b8693a12d` | `local notation "HData" (line 218)`; `local notation "KView" (line 223)`; `local notation "HView" (line 226)`; `retainedK_originalReadback (line 233)`; `retainedK_originalClass (line 249)`; `retainedH_originalReadback (line 265)`; `retainedH_originalClass (line 286)` |
| `JainFirst/Unconditional/ContinuationMovingCoefficientLabels/NativeView.lean` | `e84f3ec294998e1c4ac69a5da8da4b9b4391a7a4` | `coefficientView (line 44)`; `movingStripCoefficientView (line 110)`; `relativeStripCoefficientView (line 121)`; `endpointStripCoefficientView (line 146)`; `installedMovingCoefficientClass_readback (line 171)` |
| `JainFirst/Unconditional/ContinuationMovingCoefficientLabels/Geometry.lean` | `bf22e434455c728deb63a3d9aa366b6622031bad` | `physicalProfile_subset_movingCoefficientLower (line 76)`; `selectedTrack_subset_movingCoefficientLower (line 94)`; `relativeTrack_subset_movingCoefficientLower (line 106)`; `commonLabels_eq_nativeSupports (line 116)` |
| `JainFirst/Pairwise/NativeRelativeContinuationMovingSelected.lean` | `8891d508b7637d4d76c7a13c80db87c377f02532` | `selectedData (line 74)` |
| `JainFirst/Pairwise/NativeCylindricalSelectedComparisonInterfaces.lean` | `8a5a2afe93872640a1ddf724ac0a836127f1183f` | `Family (line 52)` |
| `JainFirst/Pairwise/NativeRelativeContinuationMovingTracks.lean` | `c581bee957f9bff77cdb737319b006672359b42e` | `lowerTrack (line 177)` |
| `JainFirst/Pairwise/NativeCylindricalSelectedComparisonGeometry.lean` | `e1b3f82a3b3585f94ee2426461fcb57e0479ca19` | `movingLowerTrack (line 66)` |
| `JainFirst/Floer/ContinuationCore.lean` | `e65f6344b036750dd06539531eedc7ee6d75d755` | `ContinuationData.ofStripData (line 43)`; `continuationTimeDerivative (line 61)`; `continuationDensity (line 68)`; `ContinuationStrip (line 75)`; `Strip.toContinuation (line 92)` |
| `JainFirst/Floer/ContinuationEnergy.lean` | `38d0cfa0353613a9586ef4e9219ea4c7c7cf0c1a` | `ContinuationStrip.energy (line 67)` |
| `JainFirst/Floer/StripCore.lean` | `cf3567c0ae12bfa12e6c5920a9b7ede1f1cb2b06` | `stripTimeDerivative (line 52)`; `stripDensity (line 58)`; `Strip.energy (line 88)` |
| `JainFirst/Pairwise/CylindricalGraphBraneAttachment.lean` | `a6d1b527c28d8c28bd380dcc5034a18d8f8de9ec` | `upperBrane (line 101)`; `upperBrane_support (line 118)`; `upperBrane_isProperMap (line 134)` |
| `JainFirst/Unconditional/ContinuationMovingCoefficientLabels/Paper.lean` | `c18b8262a3fbe2985ee9cfe4df1b7105961addae` | `retainedK_coefficientView (line 56)`; `retainedH_coefficientView (line 64)` |

## Acceptance boundary

This is a read-only source-risk review. It does not certify successful Lean elaboration, completed instance synthesis, kernel checking, a fresh four-root build, the exhaustive runtime axiom transcript, or independent full-contract acceptance. A finite source inspection cannot rule out an elaborator diagnostic or resource failure. No repair is proposed without a concrete diagnostic. The action remains Open pending the genuine compiler and review gates.
