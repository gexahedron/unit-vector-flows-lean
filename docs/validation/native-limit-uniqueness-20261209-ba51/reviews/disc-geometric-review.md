# Independent source review: designated disc geometry and mixed limits

Reviewer: child agent `/root/paper_audit`, independent of the author of the five reviewed files.

Scope: source-level mathematical and original-contract review only. This report does not certify Lean elaboration, an exhaustive axiom closure, native-family instantiation, or completion of the full six-case uniqueness action.

## Findings

No mathematical contract weakening was found in the reviewed statements and proofs. The conclusion remains uniqueness or exclusion within the designated original interior/broken/disc ranges. None of these proofs asserts uniqueness for arbitrary `FullBuilding` limits; the known separate rerooting obstruction therefore is not hidden by their statements.

`DiscFaces.fibre_eq_of_affine_read` extends the given half-plane equality over the missing point 1 using the same original evaluation point and the actual positive-affine disc gauge. It derives equality of full integral relative classes before applying the marked quotient relation. The mark condition is the actual gauge equation at 1. `face_eq_of_affine_read` retains the labelled sum side and hence identifies the original face, without assuming equality of its class or quotient point.

`DiscOverlap` compares one common mass function. Positive captured mass and the exterior estimate force the first physical ball to meet the second in the metric sense. Distinct original boundary sides have distance at least one, whereas both radii tend to zero; this gives equality of sides. The horizontal distance bound is then a multiple of the sum of the two supplied scales. The node sequences are not assumed bounded and are not changed.

`DiscStripExclusion` uses the nonstationary profile's positive energy on a compact interior window. Every real longitudinal translate preserves the window's distance from both original boundaries. Since the disc core radius tends to zero, that whole translated window lies in the complement of the disc core for all sufficiently late indices, regardless of either longitudinal node. Eventual mass greater than half the positive limit contradicts the same original-density exterior bound below that half. No relative-node bound, stationary Hamiltonian assumption, or disc-area positivity is introduced.

`DiscStrip` correctly instantiates this common mass as the original strip's Hamiltonian density. The strip profile may have different full chord ends over the same pair datum; only the source sequence is required to match the disc reading. The exterior bound uses the supplied `StripDiscReading` nodes/scales, and the marked-disc adapter discharges its area inputs on the same attached disc.

`MixedNative` obtains equality of the original input/output chords from the actual stationary-bubble face before applying the native reading. For the interior case, the accepted one-level reading supplies the nonstationary original orbit representative. For the broken case, the accepted `stripBrokenConverges_of_fullConverges_unaryFace_orbitRep` expressly reads the outer component q at c-σ; the code uses precisely that component and shift. The retained native strip sequence and the named `nativeDiscReading` agree in both cases. Both cases use the exact normalized face's area helper and need no added positivity premise for the disc.

## Remaining verification

Compile these exact source files and their actual dependencies with the owned-root warning policy. Run the required exhaustive axiom audit and independent final consumer-contract/evidence review on the final source commit. The generic `CompactMassReadback` input must still be discharged by the original ordinary and trine family theorems at the final consumers. The energy-capture and affine-comparison dependencies authored by this reviewer require a different independent reviewer.

## Source fingerprints

- `DiscFaces.lean`: `d2c74c5839f15317a042b3952409e9bdc78c97613a3b76626f8e8b547170f70a`
- `DiscOverlap.lean`: `a53c5b93bea338c0ba3b25080ad768ebc5825decce36d349810dbbf3f0ee9cf3`
- `DiscStripExclusion.lean`: `40c0a97820143ba8cbe94a75cf841d30f6379e3fee4e4aff9399e6494d94f043`
- `DiscStrip.lean`: `8d84fa421b174de87f07f0bceaa34e7806d8af3cc13e422c285d547e4d5f465a`
- `MixedNative.lean`: `c56360cf28dd1f7da380c247de520af2b26d0760697572926d10475a2eddaf27`

## DiscFaces definition-exposure refresh

Independently reviewed the sole new DiscFaces source change: import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass. That actual owner defines Disc.reparametrize with toFun := u composed with f.toFun. Exposing this definition justifies the existing EqOn-to-relative-class definitional reduction at the affine gauge step; no theorem statement, map, positive-affine gauge, full relative class, marked quotient or proof body changes. Current DiscFaces SHA256: `d2c74c5839f15317a042b3952409e9bdc78c97613a3b76626f8e8b547170f70a`. The old hosted diagnostic concerned this hidden-definition elaboration issue, not a mathematical gap; current-source compilation remains required.
